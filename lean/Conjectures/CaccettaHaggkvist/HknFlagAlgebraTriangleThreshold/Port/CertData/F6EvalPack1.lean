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
private def dw_4_0 : List DelWit6 := [⟨9344183,11640931,11636797,11575348,11341861,9244684⟩, ⟨9344186,11640932,11636798,9733173,11341861,9244684⟩, ⟨3025560,11411549,11636799,11575348,11341859,9244685⟩, ⟨9806517,11411552,11636800,11575349,11341859,9244685⟩, ⟨9344180,11411555,11636801,9733173,11341859,9244685⟩, ⟨9806524,11411550,11636802,11575348,11341860,9244685⟩, ⟨9806525,11411553,11636803,11575349,11341860,9244685⟩, ⟨9344184,11411551,11636804,11575348,11341861,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_0 : dw_4_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_0 : checkF6List 658 dw_4_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_1 : List DelWit6 := [⟨9344189,11411554,11636805,11575349,11341861,9244685⟩, ⟨9344187,11411556,11636806,9733173,11341861,9244685⟩, ⟨4638352,11153487,11568651,11604026,11341862,9244683⟩, ⟨5641881,11153490,11568652,11604027,11341862,9244683⟩, ⟨5412505,11153492,11568653,11604028,11341862,9244683⟩, ⟨11641547,11124818,11579430,11604026,11341863,9244683⟩, ⟨11641548,11153495,11579431,11604027,11341863,9244683⟩, ⟨11641549,11153497,11579432,11604028,11341863,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_1 : dw_4_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_1 : checkF6List 666 dw_4_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_2 : List DelWit6 := [⟨11641550,11124820,11579439,11604026,11341864,9244683⟩, ⟨11641551,11124825,11579440,11604027,11341864,9244683⟩, ⟨11641552,11153499,11579441,11604028,11341864,9244683⟩, ⟨9806539,11640933,11579444,11604026,11341862,9244684⟩, ⟨9806541,11640934,11579445,11604027,11341862,9244684⟩, ⟨9806540,11640935,9733685,11604028,11341862,9244684⟩, ⟨11641553,11640936,11636794,11604026,11341863,9244684⟩, ⟨11641554,11640937,11636795,11604027,11341863,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_2 : dw_4_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_2 : checkF6List 674 dw_4_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_3 : List DelWit6 := [⟨9806546,11640938,11636796,11604028,11341863,9244684⟩, ⟨11641555,11640939,11636797,11604026,11341864,9244684⟩, ⟨11641556,11640940,11636798,11604028,11341864,9244684⟩, ⟨9806542,11411557,11636799,11604026,11341862,9244685⟩, ⟨9806544,11411560,11636800,11604027,11341862,9244685⟩, ⟨9806543,11411563,11636801,11604028,11341862,9244685⟩, ⟨9806547,11411558,11636802,11604026,11341863,9244685⟩, ⟨9806548,11411561,11636803,11604027,11341863,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_3 : dw_4_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_3 : checkF6List 682 dw_4_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_4 : List DelWit6 := [⟨11641557,11411559,11636804,11604026,11341864,9244685⟩, ⟨11641558,11411562,11636805,11604027,11341864,9244685⟩, ⟨9806550,11411564,11636806,11604028,11341864,9244685⟩, ⟨4609678,11153488,11568651,11604029,11341865,9244683⟩, ⟨5412503,11153493,11568653,11604030,11341865,9244683⟩, ⟨11641559,11124821,11579439,11604029,11341866,9244683⟩, ⟨11641560,11153500,11579441,11604030,11341866,9244683⟩, ⟨11641561,11640941,11579444,11604029,11341865,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_4 : dw_4_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_4 : checkF6List 690 dw_4_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_5 : List DelWit6 := [⟨11641562,11640942,9733685,11604030,11341865,9244684⟩, ⟨11641563,11640943,11636797,11604029,11341866,9244684⟩, ⟨11641564,11640944,11636798,11604030,11341866,9244684⟩, ⟨11641565,11411565,11636799,11604029,11341865,9244685⟩, ⟨11641566,11411567,11636801,11604030,11341865,9244685⟩, ⟨11641567,11411566,11636804,11604029,11341866,9244685⟩, ⟨11641568,11411568,11636806,11604030,11341866,9244685⟩, ⟨2738821,5519404,11568651,11604031,11341859,9244686⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_5 : dw_4_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_5 : checkF6List 698 dw_4_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_6 : List DelWit6 := [⟨5641877,11124799,11568652,11604032,11341859,9244686⟩, ⟨5412499,11124809,11568653,11604033,11341859,9244686⟩, ⟨9806528,5605430,11579430,11604031,11341860,9244686⟩, ⟨9806530,11124802,11579431,11604032,11341860,9244686⟩, ⟨9806529,11124811,11579432,11604033,11341860,9244686⟩, ⟨9806533,11124792,11579439,11604031,11341861,9244686⟩, ⟨9806535,11124804,11579440,11604032,11341861,9244686⟩, ⟨9806534,11124812,11579441,11604033,11341861,9244686⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_6 : dw_4_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_6 : checkF6List 706 dw_4_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_7 : List DelWit6 := [⟨2968226,11354205,11636799,11604031,11341859,9244687⟩, ⟨9806527,11354213,11636800,11604032,11341859,9244687⟩, ⟨9806526,11354221,11636801,11604033,11341859,9244687⟩, ⟨9806531,11354206,11636802,11604031,11341860,9244687⟩, ⟨9806532,11354214,11636803,11604032,11341860,9244687⟩, ⟨9806536,11354207,11636804,11604031,11341861,9244687⟩, ⟨9806538,11354215,11636805,11604032,11341861,9244687⟩, ⟨9806537,11354222,11636806,11604033,11341861,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_7 : dw_4_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_7 : checkF6List 714 dw_4_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_8 : List DelWit6 := [⟨4638350,5519406,11568651,11604034,11341862,9244686⟩, ⟨5641879,11124800,11568652,11604035,11341862,9244686⟩, ⟨9806553,5605431,11579430,11604034,11341863,9244686⟩, ⟨9806554,11124803,11579431,11604035,11341863,9244686⟩, ⟨9806557,11124793,11579439,11604034,11341864,9244686⟩, ⟨9806558,11124805,11579440,11604035,11341864,9244686⟩, ⟨9806551,11354208,11636799,11604034,11341862,9244687⟩, ⟨9806552,11354216,11636800,11604035,11341862,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_8 : dw_4_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_8 : checkF6List 722 dw_4_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_9 : List DelWit6 := [⟨9806555,11354209,11636802,11604034,11341863,9244687⟩, ⟨9806556,11354217,11636803,11604035,11341863,9244687⟩, ⟨9806559,11354210,11636804,11604034,11341864,9244687⟩, ⟨9806560,11354218,11636805,11604035,11341864,9244687⟩, ⟨4638348,5519405,11568651,11604036,11341865,9244686⟩, ⟨5641878,11124801,11568652,11604037,11341865,9244686⟩, ⟨5412502,11124810,11568653,11604038,11341865,9244686⟩, ⟨11641569,5605433,11579439,11604036,11341866,9244686⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_9 : dw_4_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_9 : checkF6List 730 dw_4_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_10 : List DelWit6 := [⟨11641570,11124806,11579440,11604037,11341866,9244686⟩, ⟨11641571,11124813,11579441,11604038,11341866,9244686⟩, ⟨9806561,11354211,11636799,11604036,11341865,9244687⟩, ⟨9806563,11354219,11636800,11604037,11341865,9244687⟩, ⟨9806562,11354223,11636801,11604038,11341865,9244687⟩, ⟨11641572,11354212,11636804,11604036,11341866,9244687⟩, ⟨11641573,11354220,11636805,11604037,11341866,9244687⟩, ⟨9806565,11354224,11636806,11604038,11341866,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_10 : dw_4_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_10 : checkF6List 738 dw_4_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_11 : List DelWit6 := [⟨11641574,11640903,11636807,11604039,11341867,9244678⟩, ⟨11641575,11640904,11636808,11604040,11341867,9244678⟩, ⟨9770636,11640905,11636809,11604039,11044360,9244679⟩, ⟨9770637,11640906,11636810,11604040,11044360,9244679⟩, ⟨11641576,11640907,11636811,11604039,11055138,9244679⟩, ⟨11641577,11640908,11636812,11604039,11341867,9244679⟩, ⟨11641578,11640909,11636813,11604040,11341867,9244679⟩, ⟨3254864,11640910,11636809,11604041,10761219,9244680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_11 : dw_4_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_11 : checkF6List 746 dw_4_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_12 : List DelWit6 := [⟨8828019,11640912,11636810,11604042,10761219,9244680⟩, ⟨9745543,11640913,11636811,11604041,10847239,9244680⟩, ⟨9802894,11640915,11636812,11604041,11305992,9244680⟩, ⟨9802895,11640917,11636813,11604042,11305992,9244680⟩, ⟨9745640,11640918,11636811,11604043,10854433,9244680⟩, ⟨11641579,11640920,11636812,11604043,11313186,9244680⟩, ⟨11641580,11640922,11636812,11604044,11341867,9244680⟩, ⟨11641581,11640924,11636813,11604045,11341867,9244680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_12 : dw_4_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_12 : checkF6List 754 dw_4_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_13 : List DelWit6 := [⟨4609660,11339790,11568654,11575346,11341874,9244681⟩, ⟨5297818,11354162,11568655,11575347,11341874,9244681⟩, ⟨11641582,11354163,11579443,11575347,11341875,9244681⟩, ⟨4602565,11411529,11579446,11575346,11341874,9244682⟩, ⟨11641583,11411532,11579447,11575347,11341874,9244682⟩, ⟨11641584,11411530,11636807,11575346,11341875,9244682⟩, ⟨11641585,11411533,11636808,11575347,11341875,9244682⟩, ⟨2767443,11153486,11568654,11575350,11341868,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_13 : dw_4_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_13 : checkF6List 762 dw_4_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_14 : List DelWit6 := [⟨5297812,11153491,11568655,11575351,11341868,9244683⟩, ⟨7394496,11124817,11579433,11575350,11341869,9244683⟩, ⟨7394521,11153496,11579434,11575351,11341869,9244683⟩, ⟨7394486,11124819,11579442,11575350,11341870,9244683⟩, ⟨9229515,11153498,11579443,11575351,11341870,9244683⟩, ⟨3254879,11640925,11579446,11575350,11341868,9244684⟩, ⟨9229491,11640927,11579447,11575351,11341868,9244684⟩, ⟨7394498,11640928,11579453,11575350,11341869,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_14 : dw_4_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_14 : checkF6List 770 dw_4_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_15 : List DelWit6 := [⟨7394522,11640930,11579454,11575351,11341869,9244684⟩, ⟨7394488,11640931,11636807,11575350,11341870,9244684⟩, ⟨9229516,11640932,11636808,11575351,11341870,9244684⟩, ⟨3025507,11411549,11636809,11575350,11341868,9244685⟩, ⟨9229492,11411555,11636810,11575351,11341868,9244685⟩, ⟨7394497,11411550,11636811,11575350,11341869,9244685⟩, ⟨7394487,11411551,11636812,11575350,11341870,9244685⟩, ⟨9229517,11411556,11636813,11575351,11341870,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_15 : dw_4_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_15 : checkF6List 778 dw_4_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_16 : List DelWit6 := [⟨4609672,11153487,11568654,11575357,11341871,9244683⟩, ⟨5297827,11153492,11568655,11575358,11341871,9244683⟩, ⟨11641586,11124818,11579433,11575357,11341872,9244683⟩, ⟨11641587,11153497,11579434,11575358,11341872,9244683⟩, ⟨11641588,11124820,11579442,11575357,11341873,9244683⟩, ⟨11641589,11153499,11579443,11575358,11341873,9244683⟩, ⟨5297903,11640933,11579446,11575357,11341871,9244684⟩, ⟨11641590,11640935,11579447,11575358,11341871,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_16 : dw_4_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_16 : checkF6List 786 dw_4_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_17 : List DelWit6 := [⟨11641591,11640936,11579453,11575357,11341872,9244684⟩, ⟨11641592,11640938,11579454,11575358,11341872,9244684⟩, ⟨11641593,11640939,11636807,11575357,11341873,9244684⟩, ⟨11641594,11640940,11636808,11575358,11341873,9244684⟩, ⟨11641595,11411557,11636809,11575357,11341871,9244685⟩, ⟨11641596,11411563,11636810,11575358,11341871,9244685⟩, ⟨11641597,11411558,11636811,11575357,11341872,9244685⟩, ⟨11641598,11411559,11636812,11575357,11341873,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_17 : dw_4_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_17 : checkF6List 794 dw_4_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_18 : List DelWit6 := [⟨11641599,11411564,11636813,11575358,11341873,9244685⟩, ⟨4609664,11153488,11568654,11604039,11341874,9244683⟩, ⟨5297820,11153493,11568655,11604040,11341874,9244683⟩, ⟨11641600,11124821,11579442,11604039,11341875,9244683⟩, ⟨11641601,11153500,11579443,11604040,11341875,9244683⟩, ⟨4602568,11640941,11579446,11604039,11341874,9244684⟩, ⟨5297910,11640942,11579447,11604040,11341874,9244684⟩, ⟨11641602,11640943,11636807,11604039,11341875,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_18 : dw_4_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_18 : checkF6List 802 dw_4_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_19 : List DelWit6 := [⟨11641603,11640944,11636808,11604040,11341875,9244684⟩, ⟨4573921,11411565,11636809,11604039,11341874,9244685⟩, ⟨11641604,11411567,11636810,11604040,11341874,9244685⟩, ⟨11641605,11411566,11636812,11604039,11341875,9244685⟩, ⟨11641606,11411568,11636813,11604040,11341875,9244685⟩, ⟨2738761,5519404,11568654,11604041,11341868,9244686⟩, ⟨5297811,11124809,11568655,11604042,11341868,9244686⟩, ⟨11641607,5605430,11579433,11604041,11341869,9244686⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_19 : dw_4_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_19 : checkF6List 810 dw_4_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_4_20 : List DelWit6 := [⟨11641608,11124811,11579434,11604042,11341869,9244686⟩, ⟨2968256,11124792,11579442,11604041,11341870,9244686⟩, ⟨9229554,11124812,11579443,11604042,11341870,9244686⟩, ⟨2968173,11354205,11636809,11604041,11341868,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_4_20 : dw_4_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_4_20 : checkF6List 818 dw_4_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_4 (j : Fin 6583) (hlo : 658 ≤ j.val) (hhi : j.val < 822) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 666 then
    exact checkF6List_sound_off f6_ok_4_0 (by omega) (by rw [dw_len_4_0]; omega)
  else
  if hc1 : j.val < 674 then
    exact checkF6List_sound_off f6_ok_4_1 (by omega) (by rw [dw_len_4_1]; omega)
  else
  if hc2 : j.val < 682 then
    exact checkF6List_sound_off f6_ok_4_2 (by omega) (by rw [dw_len_4_2]; omega)
  else
  if hc3 : j.val < 690 then
    exact checkF6List_sound_off f6_ok_4_3 (by omega) (by rw [dw_len_4_3]; omega)
  else
  if hc4 : j.val < 698 then
    exact checkF6List_sound_off f6_ok_4_4 (by omega) (by rw [dw_len_4_4]; omega)
  else
  if hc5 : j.val < 706 then
    exact checkF6List_sound_off f6_ok_4_5 (by omega) (by rw [dw_len_4_5]; omega)
  else
  if hc6 : j.val < 714 then
    exact checkF6List_sound_off f6_ok_4_6 (by omega) (by rw [dw_len_4_6]; omega)
  else
  if hc7 : j.val < 722 then
    exact checkF6List_sound_off f6_ok_4_7 (by omega) (by rw [dw_len_4_7]; omega)
  else
  if hc8 : j.val < 730 then
    exact checkF6List_sound_off f6_ok_4_8 (by omega) (by rw [dw_len_4_8]; omega)
  else
  if hc9 : j.val < 738 then
    exact checkF6List_sound_off f6_ok_4_9 (by omega) (by rw [dw_len_4_9]; omega)
  else
  if hc10 : j.val < 746 then
    exact checkF6List_sound_off f6_ok_4_10 (by omega) (by rw [dw_len_4_10]; omega)
  else
  if hc11 : j.val < 754 then
    exact checkF6List_sound_off f6_ok_4_11 (by omega) (by rw [dw_len_4_11]; omega)
  else
  if hc12 : j.val < 762 then
    exact checkF6List_sound_off f6_ok_4_12 (by omega) (by rw [dw_len_4_12]; omega)
  else
  if hc13 : j.val < 770 then
    exact checkF6List_sound_off f6_ok_4_13 (by omega) (by rw [dw_len_4_13]; omega)
  else
  if hc14 : j.val < 778 then
    exact checkF6List_sound_off f6_ok_4_14 (by omega) (by rw [dw_len_4_14]; omega)
  else
  if hc15 : j.val < 786 then
    exact checkF6List_sound_off f6_ok_4_15 (by omega) (by rw [dw_len_4_15]; omega)
  else
  if hc16 : j.val < 794 then
    exact checkF6List_sound_off f6_ok_4_16 (by omega) (by rw [dw_len_4_16]; omega)
  else
  if hc17 : j.val < 802 then
    exact checkF6List_sound_off f6_ok_4_17 (by omega) (by rw [dw_len_4_17]; omega)
  else
  if hc18 : j.val < 810 then
    exact checkF6List_sound_off f6_ok_4_18 (by omega) (by rw [dw_len_4_18]; omega)
  else
  if hc19 : j.val < 818 then
    exact checkF6List_sound_off f6_ok_4_19 (by omega) (by rw [dw_len_4_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_4_20 (by omega) (by rw [dw_len_4_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_0 : List DelWit6 := [⟨8759998,11354221,11636810,11604042,11341868,9244687⟩, ⟨9229576,11354206,11636811,11604041,11341869,9244687⟩, ⟨2968281,11354207,11636812,11604041,11341870,9244687⟩, ⟨9229555,11354222,11636813,11604042,11341870,9244687⟩, ⟨4609671,5519406,11568654,11604043,11341871,9244686⟩, ⟨5641992,5605431,11579433,11604043,11341872,9244686⟩, ⟨11641609,11124793,11579442,11604043,11341873,9244686⟩, ⟨4573961,11354208,11636809,11604043,11341871,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_0 : dw_5_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_0 : checkF6List 822 dw_5_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_1 : List DelWit6 := [⟨11641610,11354209,11636811,11604043,11341872,9244687⟩, ⟨11641611,11354210,11636812,11604043,11341873,9244687⟩, ⟨4609662,5519405,11568654,11604044,11341874,9244686⟩, ⟨5297819,11124810,11568655,11604045,11341874,9244686⟩, ⟨2742523,5605433,11579442,11604044,11341875,9244686⟩, ⟨11641612,11124813,11579443,11604045,11341875,9244686⟩, ⟨2738909,11354211,11636809,11604044,11341874,9244687⟩, ⟨11641613,11354223,11636810,11604045,11341874,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_1 : dw_5_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_1 : checkF6List 830 dw_5_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_2 : List DelWit6 := [⟨11641614,11354212,11636812,11604044,11341875,9244687⟩, ⟨11641615,11354224,11636813,11604045,11341875,9244687⟩, ⟨9247248,11640910,11636814,11604046,10592769,9244688⟩, ⟨9806449,11640911,11636815,11604047,10592769,9244688⟩, ⟨9247275,11640912,11636816,11604048,10592769,9244688⟩, ⟨9806453,11640913,11636817,11604046,11280898,9244688⟩, ⟨9806454,11640914,11636818,11604047,11280898,9244688⟩, ⟨7412303,11640915,11636819,11604046,11280899,9244688⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_2 : dw_5_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_2 : checkF6List 838 dw_5_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_3 : List DelWit6 := [⟨9347702,11640916,11636820,11604047,11280899,9244688⟩, ⟨9347700,11640917,11636821,11604048,11280899,9244688⟩, ⟨9806467,11640918,11636817,11604049,11338246,9244688⟩, ⟨9806468,11640919,11636818,11604050,11338246,9244688⟩, ⟨9806472,11640920,11636819,11604049,11338247,9244688⟩, ⟨9806473,11640921,11636820,11604050,11338247,9244688⟩, ⟨9806480,11640922,11636819,11604051,11338248,9244688⟩, ⟨9806482,11640923,11636820,11604052,11338248,9244688⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_3 : dw_5_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_3 : checkF6List 846 dw_5_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_4 : List DelWit6 := [⟨9806481,11640924,11636821,11604053,11338248,9244688⟩, ⟨9247249,11153486,10880521,9704492,11338249,9244689⟩, ⟨9261682,11153489,10880523,9704494,11338249,9244689⟩, ⟨9247279,11153491,10880526,9704493,11338249,9244689⟩, ⟨9347708,11124817,10891299,9704492,11338250,9244689⟩, ⟨9347712,11153494,10891302,9704494,11338250,9244689⟩, ⟨9347710,11153496,10891305,9704493,11338250,9244689⟩, ⟨7383615,11124819,10891308,9704492,7610890,9244689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_4 : dw_5_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_4 : checkF6List 854 dw_5_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_5 : List DelWit6 := [⟨9347706,11124824,10891311,9704494,7610890,9244689⟩, ⟨9347703,11153498,10891314,9704493,7610890,9244689⟩, ⟨9247250,11640925,9705004,9704492,11338249,9244690⟩, ⟨9261683,11640926,9705006,9704494,11338249,9244690⟩, ⟨9247280,11640927,9705005,9704493,11338249,9244690⟩, ⟨9347709,11640928,11579455,9704492,11338250,9244690⟩, ⟨9347713,11640929,11579456,9704494,11338250,9244690⟩, ⟨9347711,11640930,11579457,9704493,11338250,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_5 : dw_5_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_5 : checkF6List 862 dw_5_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_6 : List DelWit6 := [⟨7383617,11640931,11579465,9704492,7610890,9244690⟩, ⟨9347704,11640932,11579466,9704493,7610890,9244690⟩, ⟨9247251,11411549,11636814,9704492,11338249,9244691⟩, ⟨9261684,11411552,11636815,9704494,11338249,9244691⟩, ⟨9247281,11411555,11636816,9704493,11338249,9244691⟩, ⟨7383677,11411550,11636817,9704492,11338250,9244691⟩, ⟨9347714,11411553,11636818,9704494,11338250,9244691⟩, ⟨7383616,11411551,11636819,9704492,7610890,9244691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_6 : dw_5_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_6 : checkF6List 870 dw_5_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_7 : List DelWit6 := [⟨9347707,11411554,11636820,9704494,7610890,9244691⟩, ⟨9347705,11411556,11636821,9704493,7610890,9244691⟩, ⟨4609653,11153487,10880521,11575359,11338251,9244689⟩, ⟨9089675,11153490,10880523,11575360,11338251,9244689⟩, ⟨5297798,11153492,10880526,11575361,11338251,9244689⟩, ⟨9806490,11124818,10891299,11575359,11338252,9244689⟩, ⟨9806492,11153495,10891302,11575360,11338252,9244689⟩, ⟨9806491,11153497,10891305,11575361,11338252,9244689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_7 : dw_5_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_7 : checkF6List 878 dw_5_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_8 : List DelWit6 := [⟨9347738,11124820,10891308,11575359,11338253,9244689⟩, ⟨9347744,11124825,10891311,11575360,11338253,9244689⟩, ⟨9347741,11153499,10891314,11575361,11338253,9244689⟩, ⟨5290630,11640933,9705004,11575359,11338251,9244690⟩, ⟨9089679,11640934,9705006,11575360,11338251,9244690⟩, ⟨9089677,11640935,9705005,11575361,11338251,9244690⟩, ⟨9806493,11640936,11579455,11575359,11338252,9244690⟩, ⟨9806495,11640937,11579456,11575360,11338252,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_8 : dw_5_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_8 : checkF6List 886 dw_5_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_9 : List DelWit6 := [⟨9806494,11640938,11579457,11575361,11338252,9244690⟩, ⟨9347739,11640939,11579465,11575359,11338253,9244690⟩, ⟨9347742,11640940,11579466,11575361,11338253,9244690⟩, ⟨9032331,11411557,11636814,11575359,11338251,9244691⟩, ⟨9089681,11411560,11636815,11575360,11338251,9244691⟩, ⟨9032335,11411563,11636816,11575361,11338251,9244691⟩, ⟨9806496,11411558,11636817,11575359,11338252,9244691⟩, ⟨9806497,11411561,11636818,11575360,11338252,9244691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_9 : dw_5_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_9 : checkF6List 894 dw_5_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_10 : List DelWit6 := [⟨9347740,11411559,11636819,11575359,11338253,9244691⟩, ⟨9347745,11411562,11636820,11575360,11338253,9244691⟩, ⟨9347743,11411564,11636821,11575361,11338253,9244691⟩, ⟨4602418,11153488,10880521,11575369,11338254,9244689⟩, ⟨9032317,11153493,10880526,11575370,11338254,9244689⟩, ⟨9261717,11124821,10891308,11575369,11338255,9244689⟩, ⟨9261725,11153500,10891314,11575370,11338255,9244689⟩, ⟨5290570,11640941,9705004,11575369,11338254,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_10 : dw_5_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_10 : checkF6List 902 dw_5_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_11 : List DelWit6 := [⟨9032319,11640942,9705005,11575370,11338254,9244690⟩, ⟨9261718,11640943,11579465,11575369,11338255,9244690⟩, ⟨9261726,11640944,11579466,11575370,11338255,9244690⟩, ⟨5347925,11411565,11636814,11575369,11338254,9244691⟩, ⟨9032321,11411567,11636816,11575370,11338254,9244691⟩, ⟨9261719,11411566,11636819,11575369,11338255,9244691⟩, ⟨9261727,11411568,11636821,11575370,11338255,9244691⟩, ⟨9347717,5605430,10891299,11604046,11338250,4599825⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_11 : dw_5_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_11 : checkF6List 910 dw_5_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_12 : List DelWit6 := [⟨9347720,11124802,10891302,11604047,11338250,4599825⟩, ⟨9347719,11124811,10891305,11604048,11338250,4599825⟩, ⟨7412305,11124792,10891308,11604046,7610890,4599825⟩, ⟨9347715,11124804,10891311,11604047,7610890,4599825⟩, ⟨9261690,11124812,10891314,11604048,7610890,4599825⟩, ⟨9247252,11354205,11636814,11604046,11338249,9244692⟩, ⟨9261686,11354213,11636815,11604047,11338249,9244692⟩, ⟨9247283,11354221,11636816,11604048,11338249,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_12 : dw_5_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_12 : checkF6List 918 dw_5_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_13 : List DelWit6 := [⟨9347718,11354206,11636817,11604046,11338250,9244692⟩, ⟨9347721,11354214,11636818,11604047,11338250,9244692⟩, ⟨7412306,11354207,11636819,11604046,7610890,9244692⟩, ⟨9347716,11354215,11636820,11604047,7610890,9244692⟩, ⟨9261691,11354222,11636821,11604048,7610890,9244692⟩, ⟨9806498,5605431,10891299,11604049,11338252,4599825⟩, ⟨9806499,11124803,10891302,11604050,11338252,4599825⟩, ⟨9347746,11124793,10891308,11604049,11338253,4599825⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_13 : dw_5_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_13 : checkF6List 926 dw_5_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_14 : List DelWit6 := [⟨9347748,11124805,10891311,11604050,11338253,4599825⟩, ⟨5347979,11354208,11636814,11604049,11338251,9244692⟩, ⟨9089682,11354216,11636815,11604050,11338251,9244692⟩, ⟨9806500,11354209,11636817,11604049,11338252,9244692⟩, ⟨9806501,11354217,11636818,11604050,11338252,9244692⟩, ⟨9347747,11354210,11636819,11604049,11338253,9244692⟩, ⟨9347749,11354218,11636820,11604050,11338253,9244692⟩, ⟨9261720,5605433,10891308,11604051,11338255,4599825⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_14 : dw_5_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_14 : checkF6List 934 dw_5_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_15 : List DelWit6 := [⟨9261732,11124806,10891311,11604052,11338255,4599825⟩, ⟨9261728,11124813,10891314,11604053,11338255,4599825⟩, ⟨5347924,11354211,11636814,11604051,11338254,9244692⟩, ⟨9032329,11354219,11636815,11604052,11338254,9244692⟩, ⟨9032322,11354223,11636816,11604053,11338254,9244692⟩, ⟨9261721,11354212,11636819,11604051,11338255,9244692⟩, ⟨9261733,11354220,11636820,11604052,11338255,9244692⟩, ⟨9261729,11354224,11636821,11604053,11338255,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_15 : dw_5_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_15 : checkF6List 942 dw_5_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_16 : List DelWit6 := [⟨9806566,11640918,11636822,11604054,11341856,9244688⟩, ⟨9806567,11640919,11636823,11604055,11341856,9244688⟩, ⟨9806569,11640920,11636824,11604054,11341857,9244688⟩, ⟨9806570,11640921,11636825,11604055,11341857,9244688⟩, ⟨9806572,11640922,11636824,11604056,11341858,9244688⟩, ⟨9806573,11640923,11636825,11604057,11341858,9244688⟩, ⟨9344197,11124817,10891300,9733174,11341860,9244689⟩, ⟨9344200,11153494,10891303,9733175,11341860,9244689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_16 : dw_5_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_16 : checkF6List 950 dw_5_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_17 : List DelWit6 := [⟨9344192,11124819,10891309,9733174,11341861,9244689⟩, ⟨9344195,11124824,10891312,9733175,11341861,9244689⟩, ⟨3254931,11640925,9733686,9733174,11341859,9244690⟩, ⟨9344190,11640926,9733687,9733175,11341859,9244690⟩, ⟨9344198,11640928,11579458,9733174,11341860,9244690⟩, ⟨9344201,11640929,11579459,9733175,11341860,9244690⟩, ⟨9344193,11640931,11579467,9733174,11341861,9244690⟩, ⟨3025557,11411549,11579473,9733174,11341859,9244691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_17 : dw_5_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_17 : checkF6List 958 dw_5_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_18 : List DelWit6 := [⟨9344191,11411552,11579474,9733175,11341859,9244691⟩, ⟨9344199,11411550,11636822,9733174,11341860,9244691⟩, ⟨9344202,11411553,11636823,9733175,11341860,9244691⟩, ⟨9344194,11411551,11636824,9733174,11341861,9244691⟩, ⟨9344196,11411554,11636825,9733175,11341861,9244691⟩, ⟨5555951,11124818,10891300,11575362,11341863,9244689⟩, ⟨9806582,11153495,10891303,11575363,11341863,9244689⟩, ⟨9806587,11124820,10891309,11575362,11341864,9244689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_18 : dw_5_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_18 : checkF6List 966 dw_5_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_19 : List DelWit6 := [⟨9806588,11124825,10891312,11575363,11341864,9244689⟩, ⟨9806578,11640933,9733686,11575362,11341862,9244690⟩, ⟨9806579,11640934,9733687,11575363,11341862,9244690⟩, ⟨9806583,11640936,11579458,11575362,11341863,9244690⟩, ⟨9806584,11640937,11579459,11575363,11341863,9244690⟩, ⟨9806589,11640939,11579467,11575362,11341864,9244690⟩, ⟨9806580,11411557,11579473,11575362,11341862,9244691⟩, ⟨9806581,11411560,11579474,11575363,11341862,9244691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_19 : dw_5_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_19 : checkF6List 974 dw_5_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_5_20 : List DelWit6 := [⟨9806585,11411558,11636822,11575362,11341863,9244691⟩, ⟨9806586,11411561,11636823,11575363,11341863,9244691⟩, ⟨9806590,11411559,11636824,11575362,11341864,9244691⟩, ⟨9806591,11411562,11636825,11575363,11341864,9244691⟩, ⟨4577545,11124821,10891309,11575371,11341866,9244689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_5_20 : dw_5_20.length = 5 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_5_20 : checkF6List 982 dw_5_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_5 (j : Fin 6583) (hlo : 822 ≤ j.val) (hhi : j.val < 987) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 830 then
    exact checkF6List_sound_off f6_ok_5_0 (by omega) (by rw [dw_len_5_0]; omega)
  else
  if hc1 : j.val < 838 then
    exact checkF6List_sound_off f6_ok_5_1 (by omega) (by rw [dw_len_5_1]; omega)
  else
  if hc2 : j.val < 846 then
    exact checkF6List_sound_off f6_ok_5_2 (by omega) (by rw [dw_len_5_2]; omega)
  else
  if hc3 : j.val < 854 then
    exact checkF6List_sound_off f6_ok_5_3 (by omega) (by rw [dw_len_5_3]; omega)
  else
  if hc4 : j.val < 862 then
    exact checkF6List_sound_off f6_ok_5_4 (by omega) (by rw [dw_len_5_4]; omega)
  else
  if hc5 : j.val < 870 then
    exact checkF6List_sound_off f6_ok_5_5 (by omega) (by rw [dw_len_5_5]; omega)
  else
  if hc6 : j.val < 878 then
    exact checkF6List_sound_off f6_ok_5_6 (by omega) (by rw [dw_len_5_6]; omega)
  else
  if hc7 : j.val < 886 then
    exact checkF6List_sound_off f6_ok_5_7 (by omega) (by rw [dw_len_5_7]; omega)
  else
  if hc8 : j.val < 894 then
    exact checkF6List_sound_off f6_ok_5_8 (by omega) (by rw [dw_len_5_8]; omega)
  else
  if hc9 : j.val < 902 then
    exact checkF6List_sound_off f6_ok_5_9 (by omega) (by rw [dw_len_5_9]; omega)
  else
  if hc10 : j.val < 910 then
    exact checkF6List_sound_off f6_ok_5_10 (by omega) (by rw [dw_len_5_10]; omega)
  else
  if hc11 : j.val < 918 then
    exact checkF6List_sound_off f6_ok_5_11 (by omega) (by rw [dw_len_5_11]; omega)
  else
  if hc12 : j.val < 926 then
    exact checkF6List_sound_off f6_ok_5_12 (by omega) (by rw [dw_len_5_12]; omega)
  else
  if hc13 : j.val < 934 then
    exact checkF6List_sound_off f6_ok_5_13 (by omega) (by rw [dw_len_5_13]; omega)
  else
  if hc14 : j.val < 942 then
    exact checkF6List_sound_off f6_ok_5_14 (by omega) (by rw [dw_len_5_14]; omega)
  else
  if hc15 : j.val < 950 then
    exact checkF6List_sound_off f6_ok_5_15 (by omega) (by rw [dw_len_5_15]; omega)
  else
  if hc16 : j.val < 958 then
    exact checkF6List_sound_off f6_ok_5_16 (by omega) (by rw [dw_len_5_16]; omega)
  else
  if hc17 : j.val < 966 then
    exact checkF6List_sound_off f6_ok_5_17 (by omega) (by rw [dw_len_5_17]; omega)
  else
  if hc18 : j.val < 974 then
    exact checkF6List_sound_off f6_ok_5_18 (by omega) (by rw [dw_len_5_18]; omega)
  else
  if hc19 : j.val < 982 then
    exact checkF6List_sound_off f6_ok_5_19 (by omega) (by rw [dw_len_5_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_5_20 (by omega) (by rw [dw_len_5_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_0 : List DelWit6 := [⟨5412616,11640941,9733686,11575371,11341865,9244690⟩, ⟨9806602,11640943,11579467,11575371,11341866,9244690⟩, ⟨9806601,11411565,11579473,11575371,11341865,9244691⟩, ⟨9806603,11411566,11636824,11575371,11341866,9244691⟩, ⟨2742469,11124792,10891309,11575377,11341861,4599825⟩, ⟨9344240,11124804,10891312,11575378,11341861,4599825⟩, ⟨2968218,11354205,11579473,11575377,11341859,9244692⟩, ⟨9806574,11354213,11579474,11575378,11341859,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_0 : dw_6_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_0 : checkF6List 987 dw_6_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_1 : List DelWit6 := [⟨9806576,11354206,11636822,11575377,11341860,9244692⟩, ⟨9806577,11354214,11636823,11575378,11341860,9244692⟩, ⟨9344239,11354207,11636824,11575377,11341861,9244692⟩, ⟨9344241,11354215,11636825,11575378,11341861,9244692⟩, ⟨4577505,11124793,10891309,11604054,11341864,4599825⟩, ⟨9806596,11124805,10891312,11604055,11341864,4599825⟩, ⟨9806592,11354208,11579473,11604054,11341862,9244692⟩, ⟨9806593,11354216,11579474,11604055,11341862,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_1 : dw_6_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_1 : checkF6List 995 dw_6_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_2 : List DelWit6 := [⟨9806594,11354209,11636822,11604054,11341863,9244692⟩, ⟨9806595,11354217,11636823,11604055,11341863,9244692⟩, ⟨9806597,11354210,11636824,11604054,11341864,9244692⟩, ⟨9806598,11354218,11636825,11604055,11341864,9244692⟩, ⟨2742493,5605433,10891309,11604056,11341866,4599825⟩, ⟨9806605,11124806,10891312,11604057,11341866,4599825⟩, ⟨2738939,11354211,11579473,11604056,11341865,9244692⟩, ⟨9806604,11354219,11579474,11604057,11341865,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_2 : dw_6_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_2 : checkF6List 1003 dw_6_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_3 : List DelWit6 := [⟨9806606,11354212,11636824,11604056,11341866,9244692⟩, ⟨9806607,11354220,11636825,11604057,11341866,9244692⟩, ⟨11641616,11640922,11636826,11604058,11341867,9244688⟩, ⟨11641617,11640923,11636827,11604059,11341867,9244688⟩, ⟨9806609,11640924,11636828,11604060,11341867,9244688⟩, ⟨6695606,11124819,10891310,11575352,11341870,9244689⟩, ⟨9229527,11124824,10891313,11575353,11341870,9244689⟩, ⟨9229518,11153498,10891315,9733177,11341870,9244689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_3 : dw_6_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_3 : checkF6List 1011 dw_6_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_4 : List DelWit6 := [⟨3254878,11640925,11579448,11575352,11341868,9244690⟩, ⟨9229502,11640926,11579449,11575353,11341868,9244690⟩, ⟨8759988,11640927,9733689,9733177,11341868,9244690⟩, ⟨7394503,11640928,11579460,11575352,11341869,9244690⟩, ⟨9229538,11640929,11579461,11575353,11341869,9244690⟩, ⟨7394526,11640930,11579462,9733177,11341869,9244690⟩, ⟨6695612,11640931,11579468,11575352,11341870,9244690⟩, ⟨9229519,11640932,11579469,9733177,11341870,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_4 : dw_6_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_4 : checkF6List 1019 dw_6_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_5 : List DelWit6 := [⟨3025504,11411549,11579475,11575352,11341868,9244691⟩, ⟨9229503,11411552,11579476,11575353,11341868,9244691⟩, ⟨9229493,11411555,11579477,9733177,11341868,9244691⟩, ⟨7394502,11411550,11579480,11575352,11341869,9244691⟩, ⟨9229539,11411553,11579481,11575353,11341869,9244691⟩, ⟨6695609,11411551,11636826,11575352,11341870,9244691⟩, ⟨9229528,11411554,11636827,11575353,11341870,9244691⟩, ⟨9229520,11411556,11636828,9733177,11341870,9244691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_5 : dw_6_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_5 : checkF6List 1027 dw_6_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_6 : List DelWit6 := [⟨4577536,11124820,10891310,11575364,11341873,9244689⟩, ⟨11641618,11124825,10891313,11575365,11341873,9244689⟩, ⟨11641619,11153499,10891315,11575366,11341873,9244689⟩, ⟨4602608,11640933,11579448,11575364,11341871,9244690⟩, ⟨5297933,11640934,11579449,11575365,11341871,9244690⟩, ⟨5297924,11640935,9733689,11575366,11341871,9244690⟩, ⟨11641620,11640936,11579460,11575364,11341872,9244690⟩, ⟨11641621,11640937,11579461,11575365,11341872,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_6 : dw_6_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_6 : checkF6List 1035 dw_6_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_7 : List DelWit6 := [⟨9806613,11640938,11579462,11575366,11341872,9244690⟩, ⟨11641622,11640939,11579468,11575364,11341873,9244690⟩, ⟨11641623,11640940,11579469,11575366,11341873,9244690⟩, ⟨4573952,11411557,11579475,11575364,11341871,9244691⟩, ⟨9806611,11411560,11579476,11575365,11341871,9244691⟩, ⟨9806610,11411563,11579477,11575366,11341871,9244691⟩, ⟨9806614,11411558,11579480,11575364,11341872,9244691⟩, ⟨9806615,11411561,11579481,11575365,11341872,9244691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_7 : dw_6_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_7 : checkF6List 1043 dw_6_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_8 : List DelWit6 := [⟨11641624,11411559,11636826,11575364,11341873,9244691⟩, ⟨11641625,11411562,11636827,11575365,11341873,9244691⟩, ⟨9806617,11411564,11636828,11575366,11341873,9244691⟩, ⟨4577524,11124821,10891310,11575372,11341875,9244689⟩, ⟨11641626,11153500,10891315,11575373,11341875,9244689⟩, ⟨4602563,11640941,11579448,11575372,11341874,9244690⟩, ⟨5297916,11640942,9733689,11575373,11341874,9244690⟩, ⟨11641627,11640943,11579468,11575372,11341875,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_8 : dw_6_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_8 : checkF6List 1051 dw_6_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_9 : List DelWit6 := [⟨11641628,11640944,11579469,11575373,11341875,9244690⟩, ⟨4573911,11411565,11579475,11575372,11341874,9244691⟩, ⟨8967954,11411567,11579477,11575373,11341874,9244691⟩, ⟨11641629,11411566,11636826,11575372,11341875,9244691⟩, ⟨11641630,11411568,11636828,11575373,11341875,9244691⟩, ⟨2968165,11354205,11579475,11575379,11341868,9244692⟩, ⟨9229550,11354213,11579476,11575380,11341868,9244692⟩, ⟨8759999,11354221,11579477,11575381,11341868,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_9 : dw_6_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_9 : checkF6List 1059 dw_6_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_10 : List DelWit6 := [⟨6638322,11354206,11579480,11575379,11341869,9244692⟩, ⟨9229580,11354214,11579481,11575380,11341869,9244692⟩, ⟨6638283,11354207,11636826,11575379,11341870,9244692⟩, ⟨9229569,11354215,11636827,11575380,11341870,9244692⟩, ⟨9229557,11354222,11636828,11575381,11341870,9244692⟩, ⟨4573940,11354208,11579475,11575384,11341871,9244692⟩, ⟨9806618,11354216,11579476,11575385,11341871,9244692⟩, ⟨9806619,11354209,11579480,11575384,11341872,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_10 : dw_6_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_10 : checkF6List 1067 dw_6_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_11 : List DelWit6 := [⟨9806620,11354217,11579481,11575385,11341872,9244692⟩, ⟨9806621,11354210,11636826,11575384,11341873,9244692⟩, ⟨9806622,11354218,11636827,11575385,11341873,9244692⟩, ⟨4573902,11354211,11579475,11604058,11341874,9244692⟩, ⟨8967962,11354219,11579476,11604059,11341874,9244692⟩, ⟨8967955,11354223,11579477,11604060,11341874,9244692⟩, ⟨11641631,11354212,11636826,11604058,11341875,9244692⟩, ⟨11641632,11354220,11636827,11604059,11341875,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_11 : dw_6_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_11 : checkF6List 1075 dw_6_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_12 : List DelWit6 := [⟨9806624,11354224,11636828,11604060,11341875,9244692⟩, ⟨9247253,11153486,10891342,9708067,7610915,9244693⟩, ⟨9247351,11153489,10891345,9708069,7610915,9244693⟩, ⟨9247290,11153491,10891347,9708068,7610915,9244693⟩, ⟨9347754,11153494,10891350,9708069,7610917,9244693⟩, ⟨7512744,11153496,10891352,9708068,7610917,9244693⟩, ⟨9347750,11153498,10891354,9708068,7610916,9244693⟩, ⟨9247254,11640925,11636829,9708067,7610915,9244694⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_12 : dw_6_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_12 : checkF6List 1083 dw_6_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_13 : List DelWit6 := [⟨9247352,11640926,11636830,9708069,7610915,9244694⟩, ⟨9247291,11640927,11636831,9708068,7610915,9244694⟩, ⟨7412345,11640928,11636832,9708067,7610917,9244694⟩, ⟨9347755,11640929,11636833,9708069,7610917,9244694⟩, ⟨7512745,11640930,11636834,9708068,7610917,9244694⟩, ⟨7412284,11640931,11636835,9708067,7610916,9244694⟩, ⟨9347751,11640932,11636836,9708068,7610916,9244694⟩, ⟨4602512,11153487,10891342,11604020,11341876,9244693⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_13 : dw_6_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_13 : checkF6List 1091 dw_6_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_14 : List DelWit6 := [⟨9347790,11153490,10891345,11604021,11341876,9244693⟩, ⟨9347787,11153492,10891347,9765429,11341876,9244693⟩, ⟨9347797,11153495,10891350,11604021,11341877,9244693⟩, ⟨7512787,11153497,10891352,9765429,11341877,9244693⟩, ⟨9347793,11153499,10891354,9765429,7668277,9244693⟩, ⟨5347993,11640933,11636829,11604020,11341876,9244694⟩, ⟨9347791,11640934,11636830,11604021,11341876,9244694⟩, ⟨9347788,11640935,11636831,9765429,11341876,9244694⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_14 : dw_6_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_14 : checkF6List 1099 dw_6_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_15 : List DelWit6 := [⟨7512784,11640936,11636832,11604020,11341877,9244694⟩, ⟨9347798,11640937,11636833,11604021,11341877,9244694⟩, ⟨7512788,11640938,11636834,9765429,11341877,9244694⟩, ⟨7512781,11640939,11636835,11604020,7668277,9244694⟩, ⟨9347794,11640940,11636836,9765429,7668277,9244694⟩, ⟨4602458,11153488,10891342,11604022,11341878,9244693⟩, ⟨9261753,11153493,10891347,11604023,11341878,9244693⟩, ⟨9261777,11153500,10891354,11604023,11341879,9244693⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_15 : dw_6_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_15 : checkF6List 1107 dw_6_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_16 : List DelWit6 := [⟨5347940,11640941,11636829,11604022,11341878,9244694⟩, ⟨9261754,11640942,11636831,11604023,11341878,9244694⟩, ⟨7426747,11640943,11636835,11604022,11341879,9244694⟩, ⟨9261778,11640944,11636836,11604023,11341879,9244694⟩, ⟨9247255,5519404,10891342,9708076,7610915,9244695⟩, ⟨9247354,11124799,10891345,9708078,7610915,9244695⟩, ⟨9247293,11124809,10891347,9708077,7610915,9244695⟩, ⟨7412350,5605430,10862673,9708076,7610917,9244695⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_16 : dw_6_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_16 : checkF6List 1115 dw_6_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_17 : List DelWit6 := [⟨9347759,11124802,10891350,9708078,7610917,9244695⟩, ⟨9347758,11124811,10891352,9708077,7610917,9244695⟩, ⟨7412290,11124792,10862675,9708076,7610916,9244695⟩, ⟨9347756,11124804,10862680,9708078,7610916,9244695⟩, ⟨9261736,11124812,10891354,9708077,7610916,9244695⟩, ⟨9247256,11354205,11407453,9708076,7610915,9244696⟩, ⟨9247355,11354213,11407456,9708078,7610915,9244696⟩, ⟨9247294,11354221,11407459,9708077,7610915,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_17 : dw_6_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_17 : checkF6List 1123 dw_6_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_18 : List DelWit6 := [⟨7412351,11354206,11407454,9708076,7610917,9244696⟩, ⟨9347760,11354214,11407457,9708078,7610917,9244696⟩, ⟨7412291,11354207,11407455,9708076,7610916,9244696⟩, ⟨9347757,11354215,11407458,9708078,7610916,9244696⟩, ⟨9261737,11354222,11407460,9708077,7610916,9244696⟩, ⟨4573838,5519406,10891342,9765430,11341876,9244695⟩, ⟨9347799,11124800,10891345,9765431,11341876,9244695⟩, ⟨9347805,5605431,10862673,9765430,11341877,9244695⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_18 : dw_6_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_18 : checkF6List 1131 dw_6_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_19 : List DelWit6 := [⟨9347807,11124803,10891350,9765431,11341877,9244695⟩, ⟨9347801,11124793,10862675,9765430,7668277,9244695⟩, ⟨9347803,11124805,10862680,9765431,7668277,9244695⟩, ⟨5118615,11354208,11407453,9765430,11341876,9244696⟩, ⟨9347800,11354216,11407456,9765431,11341876,9244696⟩, ⟨9347806,11354209,11407454,9765430,11341877,9244696⟩, ⟨9347808,11354217,11407457,9765431,11341877,9244696⟩, ⟨9347802,11354210,11407455,9765430,7668277,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_19 : dw_6_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_19 : checkF6List 1139 dw_6_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_6_20 : List DelWit6 := [⟨9347804,11354218,11407458,9765431,7668277,9244696⟩, ⟨4573784,5519405,10891342,11604024,11341878,9244695⟩, ⟨9261763,11124801,10891345,11604025,11341878,9244695⟩, ⟨9261756,11124810,10891347,9765433,11341878,9244695⟩, ⟨6953655,5605433,10862675,11604024,11341879,9244695⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_6_20 : dw_6_20.length = 5 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_6_20 : checkF6List 1147 dw_6_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_6 (j : Fin 6583) (hlo : 987 ≤ j.val) (hhi : j.val < 1152) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 995 then
    exact checkF6List_sound_off f6_ok_6_0 (by omega) (by rw [dw_len_6_0]; omega)
  else
  if hc1 : j.val < 1003 then
    exact checkF6List_sound_off f6_ok_6_1 (by omega) (by rw [dw_len_6_1]; omega)
  else
  if hc2 : j.val < 1011 then
    exact checkF6List_sound_off f6_ok_6_2 (by omega) (by rw [dw_len_6_2]; omega)
  else
  if hc3 : j.val < 1019 then
    exact checkF6List_sound_off f6_ok_6_3 (by omega) (by rw [dw_len_6_3]; omega)
  else
  if hc4 : j.val < 1027 then
    exact checkF6List_sound_off f6_ok_6_4 (by omega) (by rw [dw_len_6_4]; omega)
  else
  if hc5 : j.val < 1035 then
    exact checkF6List_sound_off f6_ok_6_5 (by omega) (by rw [dw_len_6_5]; omega)
  else
  if hc6 : j.val < 1043 then
    exact checkF6List_sound_off f6_ok_6_6 (by omega) (by rw [dw_len_6_6]; omega)
  else
  if hc7 : j.val < 1051 then
    exact checkF6List_sound_off f6_ok_6_7 (by omega) (by rw [dw_len_6_7]; omega)
  else
  if hc8 : j.val < 1059 then
    exact checkF6List_sound_off f6_ok_6_8 (by omega) (by rw [dw_len_6_8]; omega)
  else
  if hc9 : j.val < 1067 then
    exact checkF6List_sound_off f6_ok_6_9 (by omega) (by rw [dw_len_6_9]; omega)
  else
  if hc10 : j.val < 1075 then
    exact checkF6List_sound_off f6_ok_6_10 (by omega) (by rw [dw_len_6_10]; omega)
  else
  if hc11 : j.val < 1083 then
    exact checkF6List_sound_off f6_ok_6_11 (by omega) (by rw [dw_len_6_11]; omega)
  else
  if hc12 : j.val < 1091 then
    exact checkF6List_sound_off f6_ok_6_12 (by omega) (by rw [dw_len_6_12]; omega)
  else
  if hc13 : j.val < 1099 then
    exact checkF6List_sound_off f6_ok_6_13 (by omega) (by rw [dw_len_6_13]; omega)
  else
  if hc14 : j.val < 1107 then
    exact checkF6List_sound_off f6_ok_6_14 (by omega) (by rw [dw_len_6_14]; omega)
  else
  if hc15 : j.val < 1115 then
    exact checkF6List_sound_off f6_ok_6_15 (by omega) (by rw [dw_len_6_15]; omega)
  else
  if hc16 : j.val < 1123 then
    exact checkF6List_sound_off f6_ok_6_16 (by omega) (by rw [dw_len_6_16]; omega)
  else
  if hc17 : j.val < 1131 then
    exact checkF6List_sound_off f6_ok_6_17 (by omega) (by rw [dw_len_6_17]; omega)
  else
  if hc18 : j.val < 1139 then
    exact checkF6List_sound_off f6_ok_6_18 (by omega) (by rw [dw_len_6_18]; omega)
  else
  if hc19 : j.val < 1147 then
    exact checkF6List_sound_off f6_ok_6_19 (by omega) (by rw [dw_len_6_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_6_20 (by omega) (by rw [dw_len_6_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_0 : List DelWit6 := [⟨9261787,11124806,10862680,11604025,11341879,9244695⟩, ⟨9261779,11124813,10891354,9765433,11341879,9244695⟩, ⟨5118562,11354211,11407453,11604024,11341878,9244696⟩, ⟨9261764,11354219,11407456,11604025,11341878,9244696⟩, ⟨9261757,11354223,11407459,9765433,11341878,9244696⟩, ⟨6953658,11354212,11407455,11604024,11341879,9244696⟩, ⟨9261788,11354220,11407458,11604025,11341879,9244696⟩, ⟨9261780,11354224,11407460,9765433,11341879,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_0 : dw_7_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_0 : checkF6List 1152 dw_7_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_1 : List DelWit6 := [⟨9247257,5522979,10891342,9708076,7610924,9244697⟩, ⟨9247360,11153460,10891345,9708078,7610924,9244697⟩, ⟨9247300,11153462,10891347,9708077,7610924,9244697⟩, ⟨9347761,11153466,10891350,9708078,7610926,9244697⟩, ⟨7426735,11153469,10891352,9708077,7610926,9244697⟩, ⟨9261738,11153479,10891354,9708077,7610925,9244697⟩, ⟨9247258,11153501,11636829,9708076,7610924,9244698⟩, ⟨9247361,11153504,11636830,9708078,7610924,9244698⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_1 : dw_7_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_1 : checkF6List 1160 dw_7_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_2 : List DelWit6 := [⟨9247301,11153507,11636831,9708077,7610924,9244698⟩, ⟨7412354,11153509,11636832,9708076,7610926,9244698⟩, ⟨9347762,11153512,11636833,9708078,7610926,9244698⟩, ⟨7426736,11153515,11636834,9708077,7610926,9244698⟩, ⟨7412294,11153517,11636835,9708076,7610925,9244698⟩, ⟨9261739,11153519,11636836,9708077,7610925,9244698⟩, ⟨4602508,5522981,10891342,9765430,7668278,9244697⟩, ⟨9347809,11153461,10891345,9765431,7668278,9244697⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_2 : dw_7_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_2 : checkF6List 1168 dw_7_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_3 : List DelWit6 := [⟨9347812,11153467,10891350,9765431,7668279,9244697⟩, ⟨5347990,11153502,11636829,9765430,7668278,9244698⟩, ⟨9347810,11153505,11636830,9765431,7668278,9244698⟩, ⟨7512803,11153510,11636832,9765430,7668279,9244698⟩, ⟨9347813,11153513,11636833,9765431,7668279,9244698⟩, ⟨4602454,5522980,10891342,11604024,11341880,9244697⟩, ⟨9261768,5637685,10891345,11604025,11341880,9244697⟩, ⟨9018040,11153463,10891347,9765433,11341880,9244697⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_3 : dw_7_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_3 : checkF6List 1176 dw_7_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_4 : List DelWit6 := [⟨9261796,11153468,10891350,11604025,11341881,9244697⟩, ⟨7426783,11153470,10891352,9765433,11341881,9244697⟩, ⟨9261781,11153480,10891354,9765433,7668281,9244697⟩, ⟨5347937,11153503,11636829,11604024,11341880,9244698⟩, ⟨9261769,11153506,11636830,11604025,11341880,9244698⟩, ⟨9018043,11153508,11636831,9765433,11341880,9244698⟩, ⟨7426762,11153511,11636832,11604024,11341881,9244698⟩, ⟨9261797,11153514,11636833,11604025,11341881,9244698⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_4 : dw_7_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_4 : checkF6List 1184 dw_7_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_5 : List DelWit6 := [⟨7426784,11153516,11636834,9765433,11341881,9244698⟩, ⟨6953661,11153518,11636835,11604024,7668281,9244698⟩, ⟨9261782,11153520,11636836,9765433,7668281,9244698⟩, ⟨4638480,11153487,10891343,11604026,11341882,9244693⟩, ⟨4638495,11153490,10891346,11604027,11341882,9244693⟩, ⟨4609823,11153492,10891348,11604028,11341882,9244693⟩, ⟨11641633,11153495,10891351,11604027,11341883,9244693⟩, ⟨11641634,11153497,10891353,11604028,11341883,9244693⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_5 : dw_7_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_5 : checkF6List 1192 dw_7_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_6 : List DelWit6 := [⟨11641635,11153499,10891355,11604028,11341884,9244693⟩, ⟨4602655,11640933,11636837,11604026,11341882,9244694⟩, ⟨9806626,11640934,11636838,11604027,11341882,9244694⟩, ⟨9806625,11640935,11636839,11604028,11341882,9244694⟩, ⟨7742243,11640936,11636840,11604026,11341883,9244694⟩, ⟨11641636,11640937,11636841,11604027,11341883,9244694⟩, ⟨9806628,11640938,11636842,11604028,11341883,9244694⟩, ⟨7512866,11640939,11636843,11604026,11341884,9244694⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_6 : dw_7_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_6 : checkF6List 1200 dw_7_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_7 : List DelWit6 := [⟨9347876,11640940,11636844,11604028,11341884,9244694⟩, ⟨2767596,11153488,10891343,11604029,11341885,9244693⟩, ⟨2774813,11153493,10891348,11604030,11341885,9244693⟩, ⟨11641637,11153500,10891355,11604030,11341886,9244693⟩, ⟨2767630,11640941,11636837,11604029,11341885,9244694⟩, ⟨11641638,11640942,11636839,11604030,11341885,9244694⟩, ⟨11641639,11640943,11636843,11604029,11341886,9244694⟩, ⟨11641640,11640944,11636844,11604030,11341886,9244694⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_7 : dw_7_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_7 : checkF6List 1208 dw_7_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_8 : List DelWit6 := [⟨2738824,5519404,10891343,11604031,11313204,9244695⟩, ⟨9344244,11124799,10891346,11604032,11313204,9244695⟩, ⟨9344242,11124809,10891348,11604033,11313204,9244695⟩, ⟨9344251,5605430,10862674,11604031,11313205,9244695⟩, ⟨9344254,11124802,10891351,11604032,11313205,9244695⟩, ⟨9344253,11124811,10891353,11604033,11313205,9244695⟩, ⟨2968303,11124792,10862676,11604031,7636021,9244695⟩, ⟨9344249,11124804,10862681,11604032,7636021,9244695⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_8 : dw_7_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_8 : checkF6List 1216 dw_7_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_9 : List DelWit6 := [⟨9344247,11124812,10891355,11604033,7636021,9244695⟩, ⟨2968227,11354205,11407461,11604031,11313204,9244696⟩, ⟨9344245,11354213,11407464,11604032,11313204,9244696⟩, ⟨9344243,11354221,11407467,11604033,11313204,9244696⟩, ⟨9344252,11354206,11407462,11604031,11313205,9244696⟩, ⟨9344255,11354214,11407465,11604032,11313205,9244696⟩, ⟨9344246,11354207,11407463,11604031,7636021,9244696⟩, ⟨9344250,11354215,11407466,11604032,7636021,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_9 : dw_7_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_9 : checkF6List 1224 dw_7_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_10 : List DelWit6 := [⟨9344248,11354222,11407468,11604033,7636021,9244696⟩, ⟨2799852,5519406,10891343,11604034,11341882,9244695⟩, ⟨2803485,11124800,10891346,11604035,11341882,9244695⟩, ⟨2799886,5605431,10862674,11604034,11341883,9244695⟩, ⟨9806630,11124803,10891351,11604035,11341883,9244695⟩, ⟨2742542,11124793,10862676,11604034,11341884,9244695⟩, ⟨9347879,11124805,10862681,11604035,11341884,9244695⟩, ⟨2738973,11354208,11407461,11604034,11341882,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_10 : dw_7_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_10 : checkF6List 1232 dw_7_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_11 : List DelWit6 := [⟨9806629,11354216,11407464,11604035,11341882,9244696⟩, ⟨9806631,11354209,11407462,11604034,11341883,9244696⟩, ⟨9806632,11354217,11407465,11604035,11341883,9244696⟩, ⟨9347878,11354210,11407463,11604034,11341884,9244696⟩, ⟨9347880,11354218,11407466,11604035,11341884,9244696⟩, ⟨2742505,5519405,10891343,11604036,11341885,9244695⟩, ⟨2803483,11124801,10891346,11604037,11341885,9244695⟩, ⟨2774811,11124810,10891348,11604038,11341885,9244695⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_11 : dw_7_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_11 : checkF6List 1240 dw_7_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_12 : List DelWit6 := [⟨2742533,5605433,10862676,11604036,11341886,9244695⟩, ⟨11641641,11124806,10862681,11604037,11341886,9244695⟩, ⟨11641642,11124813,10891355,11604038,11341886,9244695⟩, ⟨2738949,11354211,11407461,11604036,11341885,9244696⟩, ⟨9806634,11354219,11407464,11604037,11341885,9244696⟩, ⟨9806633,11354223,11407467,11604038,11341885,9244696⟩, ⟨11641643,11354212,11407463,11604036,11341886,9244696⟩, ⟨11641644,11354220,11407466,11604037,11341886,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_12 : dw_7_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_12 : checkF6List 1248 dw_7_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_13 : List DelWit6 := [⟨9806636,11354224,11407468,11604038,11341886,9244696⟩, ⟨2767491,5522979,10891343,11604031,11341887,9244697⟩, ⟨2803456,11153460,10891346,11604032,11341887,9244697⟩, ⟨2774768,11153462,10891348,11604033,11341887,9244697⟩, ⟨9344280,11153466,10891351,11604032,11341888,9244697⟩, ⟨7509270,11153469,10891353,11604033,11341888,9244697⟩, ⟨9344276,11153479,10891355,11604033,11341889,9244697⟩, ⟨2767524,11153501,11636837,11604031,11341887,9244698⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_13 : dw_7_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_13 : checkF6List 1256 dw_7_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_14 : List DelWit6 := [⟨9344274,11153504,11636838,11604032,11341887,9244698⟩, ⟨3226372,11153507,11636839,11604033,11341887,9244698⟩, ⟨7509267,11153509,11636840,11604031,11341888,9244698⟩, ⟨9344281,11153512,11636841,11604032,11341888,9244698⟩, ⟨7509271,11153515,11636842,11604033,11341888,9244698⟩, ⟨2968333,11153517,11636843,11604031,11341889,9244698⟩, ⟨9344277,11153519,11636844,11604033,11341889,9244698⟩, ⟨2803433,5522981,10891343,11604034,11341890,9244697⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_14 : dw_7_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_14 : checkF6List 1264 dw_7_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_15 : List DelWit6 := [⟨2803461,11153461,10891346,11604035,11341890,9244697⟩, ⟨9347883,11153467,10891351,11604035,11341891,9244697⟩, ⟨2767643,11153502,11636837,11604034,11341890,9244698⟩, ⟨9347881,11153505,11636838,11604035,11341890,9244698⟩, ⟨7512874,11153510,11636840,11604034,11341891,9244698⟩, ⟨9347884,11153513,11636841,11604035,11341891,9244698⟩, ⟨2803430,5522980,10891343,11604036,11341892,9244697⟩, ⟨2803458,5637685,10891346,11604037,11341892,9244697⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_15 : dw_7_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_15 : checkF6List 1272 dw_7_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_16 : List DelWit6 := [⟨2774786,11153463,10891348,11604038,11341892,9244697⟩, ⟨11641645,11153468,10891351,11604037,11341893,9244697⟩, ⟨11641646,11153470,10891353,11604038,11341893,9244697⟩, ⟨11641647,11153480,10891355,11604038,11341894,9244697⟩, ⟨2767618,11153503,11636837,11604036,11341892,9244698⟩, ⟨9806638,11153506,11636838,11604037,11341892,9244698⟩, ⟨9806637,11153508,11636839,11604038,11341892,9244698⟩, ⟨7742255,11153511,11636840,11604036,11341893,9244698⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_16 : dw_7_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_16 : checkF6List 1280 dw_7_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_17 : List DelWit6 := [⟨11641648,11153514,11636841,11604037,11341893,9244698⟩, ⟨9806640,11153516,11636842,11604038,11341893,9244698⟩, ⟨7512878,11153518,11636843,11604036,11341894,9244698⟩, ⟨9347888,11153520,11636844,11604038,11341894,9244698⟩, ⟨4602545,11153488,10891344,11604039,11341895,9244693⟩, ⟨4609816,11153493,10891349,11604040,11341895,9244693⟩, ⟨11641649,11153500,10891356,11604040,11341896,9244693⟩, ⟨4602596,11640941,11636845,11604039,11341895,9244694⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_17 : dw_7_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_17 : checkF6List 1288 dw_7_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_18 : List DelWit6 := [⟨4602667,11640942,11636846,11604040,11341895,9244694⟩, ⟨6867757,11640943,11636847,11604039,11341896,9244694⟩, ⟨11641650,11640944,11636848,11604040,11341896,9244694⟩, ⟨2738764,5519404,10891344,11604041,11313206,9244695⟩, ⟨8760006,11124809,10891349,11604042,11313206,9244695⟩, ⟨2968258,11124792,10862677,11604041,11313207,9244695⟩, ⟨9229559,11124812,10891356,11604042,11313207,9244695⟩, ⟨2968174,11354205,11407469,11604041,11313206,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_18 : dw_7_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_18 : checkF6List 1296 dw_7_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_19 : List DelWit6 := [⟨8760009,11354221,11407471,11604042,11313206,9244696⟩, ⟨2968282,11354207,11407470,11604041,11313207,9244696⟩, ⟨9229560,11354222,11407472,11604042,11313207,9244696⟩, ⟨4573931,5519406,10891344,11604043,11313213,9244695⟩, ⟨2742539,11124793,10862677,11604043,11313214,9244695⟩, ⟨4573963,11354208,11407469,11604043,11313213,9244696⟩, ⟨11641651,11354210,11407470,11604043,11313214,9244696⟩, ⟨2738863,5519405,10891344,11604044,11341895,9244695⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_19 : dw_7_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_19 : checkF6List 1304 dw_7_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_7_20 : List DelWit6 := [⟨2774806,11124810,10891349,11604045,11341895,9244695⟩, ⟨2742526,5605433,10862677,11604044,11341896,9244695⟩, ⟨11641652,11124813,10891356,11604045,11341896,9244695⟩, ⟨2738911,11354211,11407469,11604044,11341895,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_7_20 : dw_7_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_7_20 : checkF6List 1312 dw_7_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_7 (j : Fin 6583) (hlo : 1152 ≤ j.val) (hhi : j.val < 1316) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 1160 then
    exact checkF6List_sound_off f6_ok_7_0 (by omega) (by rw [dw_len_7_0]; omega)
  else
  if hc1 : j.val < 1168 then
    exact checkF6List_sound_off f6_ok_7_1 (by omega) (by rw [dw_len_7_1]; omega)
  else
  if hc2 : j.val < 1176 then
    exact checkF6List_sound_off f6_ok_7_2 (by omega) (by rw [dw_len_7_2]; omega)
  else
  if hc3 : j.val < 1184 then
    exact checkF6List_sound_off f6_ok_7_3 (by omega) (by rw [dw_len_7_3]; omega)
  else
  if hc4 : j.val < 1192 then
    exact checkF6List_sound_off f6_ok_7_4 (by omega) (by rw [dw_len_7_4]; omega)
  else
  if hc5 : j.val < 1200 then
    exact checkF6List_sound_off f6_ok_7_5 (by omega) (by rw [dw_len_7_5]; omega)
  else
  if hc6 : j.val < 1208 then
    exact checkF6List_sound_off f6_ok_7_6 (by omega) (by rw [dw_len_7_6]; omega)
  else
  if hc7 : j.val < 1216 then
    exact checkF6List_sound_off f6_ok_7_7 (by omega) (by rw [dw_len_7_7]; omega)
  else
  if hc8 : j.val < 1224 then
    exact checkF6List_sound_off f6_ok_7_8 (by omega) (by rw [dw_len_7_8]; omega)
  else
  if hc9 : j.val < 1232 then
    exact checkF6List_sound_off f6_ok_7_9 (by omega) (by rw [dw_len_7_9]; omega)
  else
  if hc10 : j.val < 1240 then
    exact checkF6List_sound_off f6_ok_7_10 (by omega) (by rw [dw_len_7_10]; omega)
  else
  if hc11 : j.val < 1248 then
    exact checkF6List_sound_off f6_ok_7_11 (by omega) (by rw [dw_len_7_11]; omega)
  else
  if hc12 : j.val < 1256 then
    exact checkF6List_sound_off f6_ok_7_12 (by omega) (by rw [dw_len_7_12]; omega)
  else
  if hc13 : j.val < 1264 then
    exact checkF6List_sound_off f6_ok_7_13 (by omega) (by rw [dw_len_7_13]; omega)
  else
  if hc14 : j.val < 1272 then
    exact checkF6List_sound_off f6_ok_7_14 (by omega) (by rw [dw_len_7_14]; omega)
  else
  if hc15 : j.val < 1280 then
    exact checkF6List_sound_off f6_ok_7_15 (by omega) (by rw [dw_len_7_15]; omega)
  else
  if hc16 : j.val < 1288 then
    exact checkF6List_sound_off f6_ok_7_16 (by omega) (by rw [dw_len_7_16]; omega)
  else
  if hc17 : j.val < 1296 then
    exact checkF6List_sound_off f6_ok_7_17 (by omega) (by rw [dw_len_7_17]; omega)
  else
  if hc18 : j.val < 1304 then
    exact checkF6List_sound_off f6_ok_7_18 (by omega) (by rw [dw_len_7_18]; omega)
  else
  if hc19 : j.val < 1312 then
    exact checkF6List_sound_off f6_ok_7_19 (by omega) (by rw [dw_len_7_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_7_20 (by omega) (by rw [dw_len_7_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_0 : List DelWit6 := [⟨8960814,11354223,11407471,11604045,11341895,9244696⟩, ⟨2968358,11354212,11407470,11604044,11341896,9244696⟩, ⟨11641653,11354224,11407472,11604045,11341896,9244696⟩, ⟨2767431,5522979,10891344,11604041,11341897,9244697⟩, ⟨3226311,11153462,10891349,11604042,11341897,9244697⟩, ⟨9229588,11153479,10891356,11604042,11341898,9244697⟩, ⟨2767471,11153501,11636845,11604041,11341897,9244698⟩, ⟨3226334,11153507,11636846,11604042,11341897,9244698⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_0 : dw_8_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_0 : checkF6List 1316 dw_8_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_1 : List DelWit6 := [⟨6638306,11153517,11636847,11604041,11341898,9244698⟩, ⟨9229589,11153519,11636848,11604042,11341898,9244698⟩, ⟨2803432,5522981,10891344,11604043,11341899,9244697⟩, ⟨4602634,11153502,11636845,11604043,11341899,9244698⟩, ⟨2767532,5522980,10891344,11604044,11341900,9244697⟩, ⟨2774777,11153463,10891349,11604045,11341900,9244697⟩, ⟨11641654,11153480,10891356,11604045,11341901,9244697⟩, ⟨2767579,11153503,11636845,11604044,11341900,9244698⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_1 : dw_8_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_1 : checkF6List 1324 dw_8_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_2 : List DelWit6 := [⟨2767655,11153508,11636846,11604045,11341900,9244698⟩, ⟨6638377,11153518,11636847,11604044,11341901,9244698⟩, ⟨11641655,11153520,11636848,11604045,11341901,9244698⟩, ⟨9247259,11354205,11321437,11604046,7610915,9244699⟩, ⟨9247364,11354213,11321445,11604047,7610915,9244699⟩, ⟨9247304,11354221,11321453,11604048,7610915,9244699⟩, ⟨7412365,11354206,11321438,11604046,7610917,9244699⟩, ⟨9347818,11354214,11321446,11604047,7610917,9244699⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_2 : dw_8_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_2 : checkF6List 1332 dw_8_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_3 : List DelWit6 := [⟨7412311,11354207,11321439,11604046,7610916,9244699⟩, ⟨9347815,11354215,11321447,11604047,7610916,9244699⟩, ⟨9247405,11354222,11321454,11604048,7610916,9244699⟩, ⟨5032604,11354208,11321437,11604049,11341876,9244699⟩, ⟨9347841,11354216,11321445,11604050,11341876,9244699⟩, ⟨9347844,11354209,11321438,11604049,11341877,9244699⟩, ⟨9347846,11354217,11321446,11604050,11341877,9244699⟩, ⟨5032694,11354210,11321439,11604049,7668277,9244699⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_3 : dw_8_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_3 : checkF6List 1340 dw_8_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_4 : List DelWit6 := [⟨9347843,11354218,11321447,11604050,7668277,9244699⟩, ⟨5032551,11354211,11321437,11604051,11341878,9244699⟩, ⟨9261809,11354219,11321445,11604052,11341878,9244699⟩, ⟨9018058,11354223,11321453,11604053,11341878,9244699⟩, ⟨6867660,11354212,11321439,11604051,11341879,9244699⟩, ⟨9261827,11354220,11321447,11604052,11341879,9244699⟩, ⟨9261818,11354224,11321454,11604053,11341879,9244699⟩, ⟨9247260,5522988,3422252,9704492,7610924,9244700⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_4 : dw_8_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_4 : checkF6List 1348 dw_8_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_5 : List DelWit6 := [⟨9247367,5637686,10862655,9704494,7610924,9244700⟩, ⟨9247307,11153464,10862665,9704493,7610924,9244700⟩, ⟨9347819,11153474,10862658,9704494,7610926,9244700⟩, ⟨7394536,11153476,10862667,9704493,7610926,9244700⟩, ⟨9247406,11153484,10862668,9704493,7610925,9244700⟩, ⟨9347849,5637687,10862655,11575360,7668278,9244700⟩, ⟨5348104,11153465,10862665,11575361,7668278,9244700⟩, ⟨9347851,11153475,10862658,11575360,7668279,9244700⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_5 : dw_8_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_5 : checkF6List 1356 dw_8_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_6 : List DelWit6 := [⟨9347850,11153477,10862667,11575361,7668279,9244700⟩, ⟨9018049,5637689,10862665,11575370,11341880,9244700⟩, ⟨9261834,11153478,10862667,11575370,11341881,9244700⟩, ⟨9261821,11153485,10862668,11575370,7668281,9244700⟩, ⟨9247261,11124829,11321437,11604046,7610924,9244701⟩, ⟨9247369,11124837,11321445,11604047,7610924,9244701⟩, ⟨9247309,11124845,11321453,11604048,7610924,9244701⟩, ⟨7412367,11124832,11321438,11604046,7610926,9244701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_6 : dw_8_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_6 : checkF6List 1364 dw_8_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_7 : List DelWit6 := [⟨9347821,11124840,11321446,11604047,7610926,9244701⟩, ⟨7412313,11124835,11321439,11604046,7610925,9244701⟩, ⟨9261802,11124843,11321447,11604047,7610925,9244701⟩, ⟨9247408,11124847,11321454,11604048,7610925,9244701⟩, ⟨5032603,11124830,11321437,11604049,7668278,9244701⟩, ⟨9347852,11124838,11321445,11604050,7668278,9244701⟩, ⟨9347853,11124833,11321438,11604049,7668279,9244701⟩, ⟨9347855,11124841,11321446,11604050,7668279,9244701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_7 : dw_8_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_7 : checkF6List 1372 dw_8_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_8 : List DelWit6 := [⟨5032550,11124831,11321437,11604051,11341880,9244701⟩, ⟨9018097,11124839,11321445,11604052,11341880,9244701⟩, ⟨9018052,11124846,11321453,11604053,11341880,9244701⟩, ⟨6867699,11124834,11321438,11604051,11341881,9244701⟩, ⟨9261839,11124842,11321446,11604052,11341881,9244701⟩, ⟨6867661,11124836,11321439,11604051,7668281,9244701⟩, ⟨9261830,11124844,11321447,11604052,7668281,9244701⟩, ⟨9261823,11124848,11321454,11604053,7668281,9244701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_8 : dw_8_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_8 : checkF6List 1380 dw_8_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_9 : List DelWit6 := [⟨4573976,11354208,11321440,11604054,11341882,9244699⟩, ⟨9806641,11354216,11321448,11604055,11341882,9244699⟩, ⟨6871341,11354209,11321441,11604054,11341883,9244699⟩, ⟨9806642,11354217,11321449,11604055,11341883,9244699⟩, ⟨4577579,11354210,11321442,11604054,11341884,9244699⟩, ⟨9347890,11354218,11321450,11604055,11341884,9244699⟩, ⟨2738942,11354211,11321440,11604056,11341885,9244699⟩, ⟨9806644,11354219,11321448,11604057,11341885,9244699⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_9 : dw_8_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_9 : checkF6List 1388 dw_8_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_10 : List DelWit6 := [⟨2971942,11354212,11321442,11604056,11341886,9244699⟩, ⟨9806645,11354220,11321450,11604057,11341886,9244699⟩, ⟨9347891,11153475,10862659,11575363,11341891,9244700⟩, ⟨2738848,11124829,11321440,11575377,11341887,9244701⟩, ⟨9344282,11124837,11321448,11575378,11341887,9244701⟩, ⟨6638354,11124832,11321441,11575377,11341888,9244701⟩, ⟨9344286,11124840,11321449,11575378,11341888,9244701⟩, ⟨2968316,11124835,11321442,11575377,11341889,9244701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_10 : dw_8_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_10 : checkF6List 1396 dw_8_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_11 : List DelWit6 := [⟨9344284,11124843,11321450,11575378,11341889,9244701⟩, ⟨2738966,11124830,11321440,11604054,11341890,9244701⟩, ⟨9347892,11124838,11321448,11604055,11341890,9244701⟩, ⟨6871342,11124833,11321441,11604054,11341891,9244701⟩, ⟨9347893,11124841,11321449,11604055,11341891,9244701⟩, ⟨2738937,11124831,11321440,11604056,11341892,9244701⟩, ⟨9806646,11124839,11321448,11604057,11341892,9244701⟩, ⟨6641961,11124834,11321441,11604056,11341893,9244701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_11 : dw_8_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_11 : checkF6List 1404 dw_8_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_12 : List DelWit6 := [⟨9806647,11124842,11321449,11604057,11341893,9244701⟩, ⟨2742567,11124836,11321442,11604056,11341894,9244701⟩, ⟨9347895,11124844,11321450,11604057,11341894,9244701⟩, ⟨4573909,11354211,11321443,11604058,11341895,9244699⟩, ⟨8960822,11354219,11321451,11604059,11341895,9244699⟩, ⟨8960815,11354223,11321455,11604060,11341895,9244699⟩, ⟨6871329,11354212,11321444,11604058,11341896,9244699⟩, ⟨11641656,11354220,11321452,11604059,11341896,9244699⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_12 : dw_8_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_12 : checkF6List 1412 dw_8_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_13 : List DelWit6 := [⟨9806648,11354224,11321456,11604060,11341896,9244699⟩, ⟨11641657,11153485,10862669,11575373,11341901,9244700⟩, ⟨2738795,11124829,11321443,11575379,11341897,9244701⟩, ⟨8731404,11124837,11321451,11575380,11341897,9244701⟩, ⟨8731363,11124845,11321455,11575381,11341897,9244701⟩, ⟨6638287,11124835,11321444,11575379,11341898,9244701⟩, ⟨9229596,11124843,11321452,11575380,11341898,9244701⟩, ⟨9229591,11124847,11321456,11575381,11341898,9244701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_13 : dw_8_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_13 : checkF6List 1420 dw_8_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_14 : List DelWit6 := [⟨4573949,11124830,11321443,11575384,11341899,9244701⟩, ⟨9806649,11124838,11321451,11575385,11341899,9244701⟩, ⟨2738899,11124831,11321443,11604058,11341900,9244701⟩, ⟨8731444,11124839,11321451,11604059,11341900,9244701⟩, ⟨8731434,11124846,11321455,11604060,11341900,9244701⟩, ⟨6871330,11124836,11321444,11604058,11341901,9244701⟩, ⟨11641658,11124844,11321452,11604059,11341901,9244701⟩, ⟨9806650,11124848,11321456,11604060,11341901,9244701⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_14 : dw_8_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_14 : checkF6List 1428 dw_8_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_15 : List DelWit6 := [⟨9247262,11153501,10891357,11604046,11341902,9244702⟩, ⟨9247377,11153504,10891360,11604047,11341902,9244702⟩, ⟨9247323,11153507,10891363,11604048,11341902,9244702⟩, ⟨7412370,11153509,10891365,11604046,11341903,9244702⟩, ⟨9347857,11153512,10891368,11604047,11341903,9244702⟩, ⟨7412461,11153515,10891371,11604048,11341903,9244702⟩, ⟨7412316,11153517,10891373,11604046,11341904,9244702⟩, ⟨9247410,11153519,10891375,11604048,11341904,9244702⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_15 : dw_8_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_15 : checkF6List 1436 dw_8_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_16 : List DelWit6 := [⟨4602525,11153502,10891357,11604049,11341905,9244702⟩, ⟨8960787,11153505,10891360,11604050,11341905,9244702⟩, ⟨6867738,11153510,10891365,11604049,11341906,9244702⟩, ⟨9347872,11153513,10891368,11604050,11341906,9244702⟩, ⟨4602472,11153503,10891357,11604051,11341907,9244702⟩, ⟨8960757,11153506,10891360,11604052,11341907,9244702⟩, ⟨8960720,11153508,10891363,11604053,11341907,9244702⟩, ⟨6867713,11153511,10891365,11604051,11341908,9244702⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_16 : dw_8_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_16 : checkF6List 1444 dw_8_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_17 : List DelWit6 := [⟨9261856,11153514,10891368,11604052,11341908,9244702⟩, ⟨7426846,11153516,10891371,11604053,11341908,9244702⟩, ⟨6867672,11153518,10891373,11604051,11341909,9244702⟩, ⟨9261849,11153520,10891375,11604053,11341909,9244702⟩, ⟨4602644,11153502,10891358,11604054,11341910,9244702⟩, ⟨8967983,11153505,10891361,11604055,11341910,9244702⟩, ⟨6871350,11153510,10891366,11604054,11341911,9244702⟩, ⟨9347896,11153513,10891369,11604055,11341911,9244702⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_17 : dw_8_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_17 : checkF6List 1452 dw_8_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_18 : List DelWit6 := [⟨2767607,11153503,10891358,11604056,11341912,9244702⟩, ⟨8738602,11153506,10891361,11604057,11341912,9244702⟩, ⟨6641972,11153511,10891366,11604056,11341913,9244702⟩, ⟨9347898,11153514,10891369,11604057,11341913,9244702⟩, ⟨4602577,11153503,10891359,11604058,11341914,9244702⟩, ⟨8967973,11153506,10891362,11604059,11341914,9244702⟩, ⟨8967971,11153508,10891364,11604060,11341914,9244702⟩, ⟨6871345,11153511,10891367,11604058,11341915,9244702⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_18 : dw_8_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_18 : checkF6List 1460 dw_8_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_19 : List DelWit6 := [⟨11641659,11153514,10891370,11604059,11341915,9244702⟩, ⟨9806651,11153516,10891372,11604060,11341915,9244702⟩, ⟨6867749,11153518,10891374,11604058,11341916,9244702⟩, ⟨9347899,11153520,10891376,11604060,11341916,9244702⟩, ⟨9247263,11640925,11636829,11604061,11341917,9244703⟩, ⟨9247390,11640926,11636830,11604062,11341917,9244703⟩, ⟨9247337,11640927,11636831,11604063,11341917,9244703⟩, ⟨7412383,11640928,11636832,11604061,11341918,9244703⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_19 : dw_8_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_19 : checkF6List 1468 dw_8_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_8_20 : List DelWit6 := [⟨9247509,11640929,11636833,11604062,11341918,9244703⟩, ⟨7412472,11640930,11636834,11604063,11341918,9244703⟩, ⟨7412330,11640931,11636835,11604061,11341919,9244703⟩, ⟨9247442,11640932,11636836,11604063,11341919,9244703⟩, ⟨5348001,11640933,11636829,11604064,11341920,9244703⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_8_20 : dw_8_20.length = 5 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_8_20 : checkF6List 1476 dw_8_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_8 (j : Fin 6583) (hlo : 1316 ≤ j.val) (hhi : j.val < 1481) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 1324 then
    exact checkF6List_sound_off f6_ok_8_0 (by omega) (by rw [dw_len_8_0]; omega)
  else
  if hc1 : j.val < 1332 then
    exact checkF6List_sound_off f6_ok_8_1 (by omega) (by rw [dw_len_8_1]; omega)
  else
  if hc2 : j.val < 1340 then
    exact checkF6List_sound_off f6_ok_8_2 (by omega) (by rw [dw_len_8_2]; omega)
  else
  if hc3 : j.val < 1348 then
    exact checkF6List_sound_off f6_ok_8_3 (by omega) (by rw [dw_len_8_3]; omega)
  else
  if hc4 : j.val < 1356 then
    exact checkF6List_sound_off f6_ok_8_4 (by omega) (by rw [dw_len_8_4]; omega)
  else
  if hc5 : j.val < 1364 then
    exact checkF6List_sound_off f6_ok_8_5 (by omega) (by rw [dw_len_8_5]; omega)
  else
  if hc6 : j.val < 1372 then
    exact checkF6List_sound_off f6_ok_8_6 (by omega) (by rw [dw_len_8_6]; omega)
  else
  if hc7 : j.val < 1380 then
    exact checkF6List_sound_off f6_ok_8_7 (by omega) (by rw [dw_len_8_7]; omega)
  else
  if hc8 : j.val < 1388 then
    exact checkF6List_sound_off f6_ok_8_8 (by omega) (by rw [dw_len_8_8]; omega)
  else
  if hc9 : j.val < 1396 then
    exact checkF6List_sound_off f6_ok_8_9 (by omega) (by rw [dw_len_8_9]; omega)
  else
  if hc10 : j.val < 1404 then
    exact checkF6List_sound_off f6_ok_8_10 (by omega) (by rw [dw_len_8_10]; omega)
  else
  if hc11 : j.val < 1412 then
    exact checkF6List_sound_off f6_ok_8_11 (by omega) (by rw [dw_len_8_11]; omega)
  else
  if hc12 : j.val < 1420 then
    exact checkF6List_sound_off f6_ok_8_12 (by omega) (by rw [dw_len_8_12]; omega)
  else
  if hc13 : j.val < 1428 then
    exact checkF6List_sound_off f6_ok_8_13 (by omega) (by rw [dw_len_8_13]; omega)
  else
  if hc14 : j.val < 1436 then
    exact checkF6List_sound_off f6_ok_8_14 (by omega) (by rw [dw_len_8_14]; omega)
  else
  if hc15 : j.val < 1444 then
    exact checkF6List_sound_off f6_ok_8_15 (by omega) (by rw [dw_len_8_15]; omega)
  else
  if hc16 : j.val < 1452 then
    exact checkF6List_sound_off f6_ok_8_16 (by omega) (by rw [dw_len_8_16]; omega)
  else
  if hc17 : j.val < 1460 then
    exact checkF6List_sound_off f6_ok_8_17 (by omega) (by rw [dw_len_8_17]; omega)
  else
  if hc18 : j.val < 1468 then
    exact checkF6List_sound_off f6_ok_8_18 (by omega) (by rw [dw_len_8_18]; omega)
  else
  if hc19 : j.val < 1476 then
    exact checkF6List_sound_off f6_ok_8_19 (by omega) (by rw [dw_len_8_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_8_20 (by omega) (by rw [dw_len_8_20]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_0 : List DelWit6 := [⟨5348119,11640934,11636830,11604065,11341920,9244703⟩, ⟨5348090,11640935,11636831,11604066,11341920,9244703⟩, ⟨6953753,11640936,11636832,11604064,11341921,9244703⟩, ⟨9261872,11640937,11636833,11604065,11341921,9244703⟩, ⟨6968108,11640938,11636834,11604066,11341921,9244703⟩, ⟨5118719,11640939,11636835,11604064,11341922,9244703⟩, ⟨5362472,11640940,11636836,11604066,11341922,9244703⟩, ⟨5347948,11640941,11636829,11604067,11341923,9244703⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_0 : dw_9_0.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_0 : checkF6List 1481 dw_9_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_1 : List DelWit6 := [⟨5348052,11640942,11636831,11604068,11341923,9244703⟩, ⟨6953686,11640943,11636835,11604067,11341924,9244703⟩, ⟨9261860,11640944,11636836,11604068,11341924,9244703⟩, ⟨3254949,11640925,11636837,11604069,11341925,9244703⟩, ⟨3255068,11640926,11636838,11604070,11341925,9244703⟩, ⟨3255043,11640927,11636839,11604071,11341925,9244703⟩, ⟨3025694,11640928,11636840,11604069,11341926,9244703⟩, ⟨3265847,11640929,11636841,11604070,11341926,9244703⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_1 : dw_9_1.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_1 : checkF6List 1489 dw_9_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_2 : List DelWit6 := [⟨3036469,11640930,11636842,11604071,11341926,9244703⟩, ⟨3025670,11640931,11636843,11604069,11341927,9244703⟩, ⟨3265842,11640932,11636844,11604071,11341927,9244703⟩, ⟨4602656,11640933,11636837,11604072,11341928,9244703⟩, ⟨4609850,11640934,11636838,11604073,11341928,9244703⟩, ⟨4609848,11640935,11636839,11604074,11341928,9244703⟩, ⟨6871355,11640936,11636840,11604072,11341929,9244703⟩, ⟨11641660,11640937,11636841,11604073,11341929,9244703⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_2 : dw_9_2.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_2 : checkF6List 1497 dw_9_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_3 : List DelWit6 := [⟨9806652,11640938,11636842,11604074,11341929,9244703⟩, ⟨4574010,11640939,11636843,11604072,11341930,9244703⟩, ⟨9347900,11640940,11636844,11604074,11341930,9244703⟩, ⟨2767631,11640941,11636837,11604075,11341931,9244703⟩, ⟨2767669,11640942,11636839,11604076,11341931,9244703⟩, ⟨2968375,11640943,11636843,11604075,11341932,9244703⟩, ⟨9261884,11640944,11636844,11604076,11341932,9244703⟩, ⟨3254896,11640925,11636845,11604077,11341933,9244703⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_3 : dw_9_3.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_3 : checkF6List 1505 dw_9_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_4 : List DelWit6 := [⟨3255004,11640927,11636846,11604078,11341933,9244703⟩, ⟨3025632,11640931,11636847,11604077,11341934,9244703⟩, ⟨3255080,11640932,11636848,11604078,11341934,9244703⟩, ⟨4602597,11640941,11636845,11604079,11341935,9244703⟩, ⟨4602668,11640942,11636846,11604080,11341935,9244703⟩, ⟨6867760,11640943,11636847,11604079,11341936,9244703⟩, ⟨9247548,11640944,11636848,11604080,11341936,9244703⟩, ⟨11641457,11640945,11636849,11604081,11341937,9244672⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_4 : dw_9_4.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_4 : checkF6List 1513 dw_9_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_5 : List DelWit6 := [⟨11641458,11640946,11636850,11044880,11044395,9244673⟩, ⟨11641459,11640947,11636851,11044907,11044395,9244673⟩, ⟨11641460,11640948,11636852,11604081,11044395,9244673⟩, ⟨11641461,11640949,11636853,11044880,11341937,9244673⟩, ⟨11641462,11640950,11636854,11604081,11341937,9244673⟩, ⟨11641463,11640951,11636850,11604082,10761250,9244674⟩, ⟨11641464,11640952,11636851,11604083,10761250,9244674⟩, ⟨11641465,11640953,11636852,11604084,10761250,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_5 : dw_9_5.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_5 : checkF6List 1521 dw_9_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_6 : List DelWit6 := [⟨11641466,11640954,11636853,11604082,11306027,9244674⟩, ⟨11641467,11640955,11636854,11604084,11306027,9244674⟩, ⟨11641468,11640956,7637070,11604082,10757640,9244675⟩, ⟨11641469,11640957,11407474,11604083,10757640,9244675⟩, ⟨9741949,9709181,11407477,11604084,10757640,9244675⟩, ⟨11641470,11640958,7637072,11604082,10761250,9244675⟩, ⟨11641471,11640959,11407475,11604083,10761250,9244675⟩, ⟨11641472,11640960,7637071,11604082,11306027,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_6 : dw_9_6.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_6 : checkF6List 1529 dw_9_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_7 : List DelWit6 := [⟨11641473,11640961,11407476,11604083,11306027,9244675⟩, ⟨11641474,11640962,11407478,11604084,11306027,9244675⟩, ⟨11641475,11640963,11636853,11604085,11341937,9244674⟩, ⟨11641476,11640964,11636854,11604086,11341937,9244674⟩, ⟨11641477,11640965,7637070,11604085,11044368,9244675⟩, ⟨11641478,11640966,11407477,11604086,11044368,9244675⟩, ⟨11641479,11640967,7637072,11604085,11044395,9244675⟩, ⟨11641480,11640968,7637071,11604085,11341937,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_7 : dw_9_7.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_7 : checkF6List 1537 dw_9_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_8 : List DelWit6 := [⟨11641481,11640969,11407478,11604086,11341937,9244675⟩, ⟨3254862,1157710,7637070,5539918,10761220,9244676⟩, ⟨8828021,8565877,11407474,11145330,10761220,9244676⟩, ⟨9745541,9712773,7637072,5539918,10761224,9244676⟩, ⟨9745542,9712774,11407475,11145330,10761224,9244676⟩, ⟨11641482,11640970,7637071,5539918,11306000,9244676⟩, ⟨11641483,11640971,11407476,11145330,11306000,9244676⟩, ⟨9802891,9798795,11407478,11145333,11306000,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_8 : dw_9_8.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_8 : checkF6List 1545 dw_9_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_9 : List DelWit6 := [⟨11641484,11640972,7637072,5539920,10761250,9244676⟩, ⟨11641485,11640973,11407475,11145331,10761250,9244676⟩, ⟨11641486,11640974,7637071,5539920,11306027,9244676⟩, ⟨11641487,11640975,11407476,11145331,11306027,9244676⟩, ⟨11641488,11640976,7637071,5539919,11341937,9244676⟩, ⟨11641489,11640977,11407476,11145332,11341937,9244676⟩, ⟨11641490,11640978,11407478,11145334,11341937,9244676⟩, ⟨3254877,1157725,9733710,9733198,7636046,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_9 : dw_9_9.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_9 : checkF6List 1553 dw_9_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_10 : List DelWit6 := [⟨11641491,11640979,9733712,9733200,7636046,9244677⟩, ⟨11641492,11640980,9733711,9733199,7636046,9244677⟩, ⟨11641493,11640981,11636850,9733198,7636048,9244677⟩, ⟨11641494,11640982,11636851,9733200,7636048,9244677⟩, ⟨11641495,11640983,11636852,9733199,7636048,9244677⟩, ⟨11641496,11640984,11636853,9733198,7636047,9244677⟩, ⟨11641497,11640985,11636854,9733199,7636047,9244677⟩, ⟨11641498,11640986,9733710,11604082,11341938,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_10 : dw_9_10.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_10 : checkF6List 1561 dw_9_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_11 : List DelWit6 := [⟨11641499,11640987,9733712,11604083,11341938,9244677⟩, ⟨11641500,11640988,9733711,11604084,11341938,9244677⟩, ⟨11641501,11640989,11636850,11604082,11341939,9244677⟩, ⟨11641502,11640990,11636851,11604083,11341939,9244677⟩, ⟨11641503,11640991,11636852,11604084,11341939,9244677⟩, ⟨11641504,11640992,11636853,11604082,11341940,9244677⟩, ⟨11641505,11640993,11636854,11604084,11341940,9244677⟩, ⟨11641506,11640994,9733710,11604085,11341941,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_11 : dw_9_11.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_11 : checkF6List 1569 dw_9_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_12 : List DelWit6 := [⟨11641507,11640995,9733711,11604086,11341941,9244677⟩, ⟨11641508,11640996,11636853,11604085,11341942,9244677⟩, ⟨11641509,11640997,11636854,11604086,11341942,9244677⟩, ⟨11641510,11640951,11636855,11604087,10592801,9244678⟩, ⟨11641511,11640952,11636856,11604088,10592801,9244678⟩, ⟨9806503,11640953,11636857,11604089,10592801,9244678⟩, ⟨11641512,11640954,11636858,11604087,11280930,9244678⟩, ⟨11641513,11640955,11636859,11604089,11280930,9244678⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_12 : dw_9_12.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_12 : checkF6List 1577 dw_9_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_13 : List DelWit6 := [⟨9770615,11640956,11636860,11604087,10556935,9244679⟩, ⟨9770617,11640957,11636861,11604088,10556935,9244679⟩, ⟨9806504,11640958,11636862,11604087,10592801,9244679⟩, ⟨9806505,11640959,11636863,11604088,10592801,9244679⟩, ⟨11641514,11640960,11636864,11604087,11280930,9244679⟩, ⟨11641515,11640961,11636865,11604088,11280930,9244679⟩, ⟨9806507,11640962,11636866,11604089,11280930,9244679⟩, ⟨11641516,11640963,11636858,11604090,11338283,9244678⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_13 : dw_9_13.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_13 : checkF6List 1585 dw_9_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_14 : List DelWit6 := [⟨11641517,11640964,11636859,11604091,11338283,9244678⟩, ⟨9770622,11640965,11636860,11604090,11015688,9244679⟩, ⟨9770623,11640966,9705085,11604091,11015688,9244679⟩, ⟨11641518,11640967,11636862,11604090,11022882,9244679⟩, ⟨11641519,11640968,11636864,11604090,11338283,9244679⟩, ⟨11641520,11640969,11636866,11604091,11338283,9244679⟩, ⟨9802880,11640970,11636864,11604092,11277320,9244680⟩, ⟨9802882,11640971,11636865,11604093,11277320,9244680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_14 : dw_9_14.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_14 : checkF6List 1593 dw_9_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_15 : List DelWit6 := [⟨9806508,11640972,11636862,11604094,10592801,9244680⟩, ⟨9806509,11640973,11636863,11604095,10592801,9244680⟩, ⟨9806511,11640974,11636864,11604094,11280930,9244680⟩, ⟨9806512,11640975,11636865,11604095,11280930,9244680⟩, ⟨11641521,11640976,11636864,11604096,11338283,9244680⟩, ⟨11641522,11640977,11636865,11604097,11338283,9244680⟩, ⟨9806514,11640978,11636866,11604098,11338283,9244680⟩, ⟨4638346,11339793,11568657,11568175,11338287,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_15 : dw_9_15.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_15 : checkF6List 1601 dw_9_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_16 : List DelWit6 := [⟨5641876,11339823,11568658,11568176,11338287,9244681⟩, ⟨5412504,11354226,11568659,11568177,11338287,9244681⟩, ⟨11641523,11339824,11568688,11568176,11338288,9244681⟩, ⟨11641524,11354227,11568689,11568177,11338288,9244681⟩, ⟨11641525,11354228,11579508,11568177,11338289,9244681⟩, ⟨11641526,11411580,9705023,11568175,11338287,9244682⟩, ⟨11641527,11411582,9705025,11568176,11338287,9244682⟩, ⟨11641528,11411584,9705024,11568177,11338287,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_16 : dw_9_16.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_16 : checkF6List 1609 dw_9_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_17 : List DelWit6 := [⟨11641529,11411581,11636855,11568175,11338288,9244682⟩, ⟨11641530,11411583,11636856,11568176,11338288,9244682⟩, ⟨11641531,11411585,11636857,11568177,11338288,9244682⟩, ⟨11641532,7612541,11636858,11568175,11338289,9244682⟩, ⟨11641533,11411586,11636859,11568177,11338289,9244682⟩, ⟨2742405,4372497,11568657,11575410,11338290,9244681⟩, ⟨5641875,11339826,11568658,11575411,11338290,9244681⟩, ⟨5412501,11354229,11568659,11575412,11338290,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_17 : dw_9_17.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_17 : checkF6List 1617 dw_9_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_18 : List DelWit6 := [⟨2971810,11339796,11579506,11575410,11338291,9244681⟩, ⟨11641534,11339827,11579507,11575411,11338291,9244681⟩, ⟨11641535,11354230,11579508,11575412,11338291,9244681⟩, ⟨11641536,11411589,9705023,11575410,11338290,9244682⟩, ⟨11641537,11411591,9705025,11575411,11338290,9244682⟩, ⟨11641538,11411592,9705024,11575412,11338290,9244682⟩, ⟨11641539,11411590,11636858,11575410,11338291,9244682⟩, ⟨11641540,11411593,11636859,11575412,11338291,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_18 : dw_9_18.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_18 : checkF6List 1625 dw_9_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_19 : List DelWit6 := [⟨11641541,7669841,11636860,11575410,11338290,7381002⟩, ⟨11641542,11354234,11636861,11575411,11338290,7381002⟩, ⟨11641543,11411587,9705085,11575412,11338290,7381002⟩, ⟨11641544,7669842,11636864,11575410,11338291,7381002⟩, ⟨11641545,11354235,11636865,11575411,11338291,7381002⟩, ⟨11641546,11411588,11636866,11575412,11338291,7381002⟩, ⟨4609674,670286,11568657,9704511,11338284,9244683⟩, ⟨5641880,5523077,11568658,9704513,11338284,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_19 : dw_9_19.length = 8 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_19 : checkF6List 1633 dw_9_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_9_20 : List DelWit6 := [⟨5412500,11153546,11568659,9704512,11338284,9244683⟩, ⟨9806518,5519493,11568687,9704511,11338285,9244683⟩, ⟨9806520,11153548,11568688,9704513,11338285,9244683⟩, ⟨9806519,11153550,11568689,9704512,11338285,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_9_20 : dw_9_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_9_20 : checkF6List 1641 dw_9_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_9 (j : Fin 6583) (hlo : 1481 ≤ j.val) (hhi : j.val < 1645) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 1489 then
    exact checkF6List_sound_off f6_ok_9_0 (by omega) (by rw [dw_len_9_0]; omega)
  else
  if hc1 : j.val < 1497 then
    exact checkF6List_sound_off f6_ok_9_1 (by omega) (by rw [dw_len_9_1]; omega)
  else
  if hc2 : j.val < 1505 then
    exact checkF6List_sound_off f6_ok_9_2 (by omega) (by rw [dw_len_9_2]; omega)
  else
  if hc3 : j.val < 1513 then
    exact checkF6List_sound_off f6_ok_9_3 (by omega) (by rw [dw_len_9_3]; omega)
  else
  if hc4 : j.val < 1521 then
    exact checkF6List_sound_off f6_ok_9_4 (by omega) (by rw [dw_len_9_4]; omega)
  else
  if hc5 : j.val < 1529 then
    exact checkF6List_sound_off f6_ok_9_5 (by omega) (by rw [dw_len_9_5]; omega)
  else
  if hc6 : j.val < 1537 then
    exact checkF6List_sound_off f6_ok_9_6 (by omega) (by rw [dw_len_9_6]; omega)
  else
  if hc7 : j.val < 1545 then
    exact checkF6List_sound_off f6_ok_9_7 (by omega) (by rw [dw_len_9_7]; omega)
  else
  if hc8 : j.val < 1553 then
    exact checkF6List_sound_off f6_ok_9_8 (by omega) (by rw [dw_len_9_8]; omega)
  else
  if hc9 : j.val < 1561 then
    exact checkF6List_sound_off f6_ok_9_9 (by omega) (by rw [dw_len_9_9]; omega)
  else
  if hc10 : j.val < 1569 then
    exact checkF6List_sound_off f6_ok_9_10 (by omega) (by rw [dw_len_9_10]; omega)
  else
  if hc11 : j.val < 1577 then
    exact checkF6List_sound_off f6_ok_9_11 (by omega) (by rw [dw_len_9_11]; omega)
  else
  if hc12 : j.val < 1585 then
    exact checkF6List_sound_off f6_ok_9_12 (by omega) (by rw [dw_len_9_12]; omega)
  else
  if hc13 : j.val < 1593 then
    exact checkF6List_sound_off f6_ok_9_13 (by omega) (by rw [dw_len_9_13]; omega)
  else
  if hc14 : j.val < 1601 then
    exact checkF6List_sound_off f6_ok_9_14 (by omega) (by rw [dw_len_9_14]; omega)
  else
  if hc15 : j.val < 1609 then
    exact checkF6List_sound_off f6_ok_9_15 (by omega) (by rw [dw_len_9_15]; omega)
  else
  if hc16 : j.val < 1617 then
    exact checkF6List_sound_off f6_ok_9_16 (by omega) (by rw [dw_len_9_16]; omega)
  else
  if hc17 : j.val < 1625 then
    exact checkF6List_sound_off f6_ok_9_17 (by omega) (by rw [dw_len_9_17]; omega)
  else
  if hc18 : j.val < 1633 then
    exact checkF6List_sound_off f6_ok_9_18 (by omega) (by rw [dw_len_9_18]; omega)
  else
  if hc19 : j.val < 1641 then
    exact checkF6List_sound_off f6_ok_9_19 (by omega) (by rw [dw_len_9_19]; omega)
  else
  exact checkF6List_sound_off f6_ok_9_20 (by omega) (by rw [dw_len_9_20]; omega)
end HknPort.CH96a.CertData
