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
private def dw_0_0 : List DelWit6 := [⟨11641344,11640832,11636736,11603968,11341824,9244672⟩, ⟨11641345,11640833,11636737,11603969,11341824,9244672⟩, ⟨11641346,11640834,11636738,11603969,11341825,9244672⟩, ⟨11641347,11640835,11636739,9768961,11341825,9244672⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_0 : dw_0_0.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_0 : checkF6List 0 dw_0_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_1 : List DelWit6 := [⟨11641348,11640836,11636740,9768961,7671809,9244672⟩, ⟨11641349,11640837,11636741,11603969,11341825,9244673⟩, ⟨11641350,11640838,11636738,11603970,11341826,9244672⟩, ⟨11641351,11640839,11636739,11603971,11341826,9244672⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_1 : dw_0_1.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_1 : checkF6List 4 dw_0_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_2 : List DelWit6 := [⟨11641352,11640840,11636740,11603971,11341827,9244672⟩, ⟨11641353,11640841,9342977,11145217,11112449,9244673⟩, ⟨11641354,11640842,9801731,11603970,11112449,9244673⟩, ⟨11641355,11640843,7737348,11145217,11341826,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_2 : dw_0_2.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_2 : checkF6List 8 dw_0_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_3 : List DelWit6 := [⟨11641356,11640844,11636741,11603970,11341826,9244673⟩, ⟨11641357,11640845,9801733,11603971,11341826,9244673⟩, ⟨11641358,11640846,7507971,11145217,11341827,9244673⟩, ⟨11641359,11640847,9342981,11603971,11341827,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_3 : dw_0_3.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_3 : checkF6List 12 dw_0_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_4 : List DelWit6 := [⟨11641360,11640848,11636740,11603972,11341828,9244672⟩, ⟨11641361,11640849,7737348,5640193,11112451,9244673⟩, ⟨11641362,11640850,11636741,11145219,11112451,9244673⟩, ⟨11641363,11640851,9801733,11603972,11112451,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_4 : dw_0_4.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_4 : checkF6List 16 dw_0_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_5 : List DelWit6 := [⟨11641364,11640852,9342981,11603972,11341828,9244673⟩, ⟨11641365,11640853,7737348,5640196,11341826,9244674⟩, ⟨11641366,11640854,11636741,11603973,11341826,9244674⟩, ⟨11641367,11640855,7507971,5640196,11341827,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_5 : dw_0_5.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_5 : checkF6List 20 dw_0_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_6 : List DelWit6 := [⟨11641368,11640856,9342981,9768965,11341827,9244674⟩, ⟨11641369,11640857,7737346,5640196,11341827,9244675⟩, ⟨11641370,11640858,7737349,11603973,11341827,9244675⟩, ⟨11641371,11640859,9342981,9080837,11341828,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_6 : dw_0_6.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_6 : checkF6List 24 dw_0_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_7 : List DelWit6 := [⟨11641372,11640860,7737347,5410819,11112451,9244675⟩, ⟨11641373,11640861,7507973,9080837,11341828,9244675⟩, ⟨11641374,11640862,7737349,5640197,11341828,9244676⟩, ⟨11641375,11640863,11636741,11603973,11341829,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_7 : dw_0_7.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_7 : checkF6List 28 dw_0_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_8 : List DelWit6 := [⟨11641376,11640838,11636742,11603974,11341830,9244672⟩, ⟨11641377,11640839,11636743,11603975,11341830,9244672⟩, ⟨11641378,11640840,11636744,11603975,11341831,9244672⟩, ⟨11641379,11640841,11636745,11059202,11055106,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_8 : dw_0_8.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_8 : checkF6List 32 dw_0_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_9 : List DelWit6 := [⟨11641380,11640842,11636746,11603974,11055106,9244673⟩, ⟨11641381,9777162,9744394,11603975,11055106,9244673⟩, ⟨11641382,11640843,11636747,11059202,11341830,9244673⟩, ⟨11641383,11640844,11636748,11603974,11341830,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_9 : dw_0_9.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_9 : checkF6List 36 dw_0_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_10 : List DelWit6 := [⟨11641384,11640845,11636749,11603975,11341830,9244673⟩, ⟨11641385,11640846,11636750,11059202,11341831,9244673⟩, ⟨11641386,11640847,11636751,11603975,11341831,9244673⟩, ⟨11641387,11640848,11636744,11603976,11341832,9244672⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_10 : dw_0_10.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_10 : checkF6List 40 dw_0_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_11 : List DelWit6 := [⟨11641388,9089033,11636745,11059203,11055107,9244673⟩, ⟨11641389,9089038,11636746,11145223,11055107,9244673⟩, ⟨11641390,9089035,9744394,11603976,11055107,9244673⟩, ⟨11641391,11640849,11636747,11059203,11112455,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_11 : dw_0_11.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_11 : checkF6List 44 dw_0_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_12 : List DelWit6 := [⟨11641392,11640850,11636748,11145223,11112455,9244673⟩, ⟨11641393,11640851,11636749,11603976,11112455,9244673⟩, ⟨11641394,6995985,11636750,11059203,11341832,9244673⟩, ⟨11641395,11640852,11636751,11603976,11341832,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_12 : dw_0_12.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_12 : checkF6List 48 dw_0_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_13 : List DelWit6 := [⟨11641396,9805835,11636747,11603977,11313154,9244674⟩, ⟨11641397,9805837,11636748,11603978,11313154,9244674⟩, ⟨11641398,9347082,11636750,11603977,11313155,9244674⟩, ⟨11641399,9347084,11636751,9740298,11313155,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_13 : dw_0_13.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_13 : checkF6List 52 dw_0_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_14 : List DelWit6 := [⟨11641400,7426058,7651338,11603977,11313155,9244675⟩, ⟨11641401,9347087,11407373,11603978,11313155,9244675⟩, ⟨11641402,11640853,11636747,11603979,11341830,9244674⟩, ⟨11641403,11640854,11636748,11603980,11341830,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_14 : dw_0_14.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_14 : checkF6List 56 dw_0_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_15 : List DelWit6 := [⟨11641404,9805846,11636749,11603981,11341830,9244674⟩, ⟨11641405,11640855,11636750,11603979,11341831,9244674⟩, ⟨11641406,11640856,11636751,11603981,11341831,9244674⟩, ⟨11641407,9777169,11407369,11603979,11055106,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_15 : dw_0_15.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_15 : checkF6List 60 dw_0_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_16 : List DelWit6 := [⟨11641408,9777171,11407371,11603980,11055106,9244675⟩, ⟨11641409,9777170,11407374,11603981,11055106,9244675⟩, ⟨11641410,9805847,11407370,11603979,11341830,9244675⟩, ⟨11641411,9805848,11407372,11603980,11341830,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_16 : dw_0_16.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_16 : checkF6List 64 dw_0_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_17 : List DelWit6 := [⟨11641412,11640857,7651338,11603979,11341831,9244675⟩, ⟨11641413,11640858,11407373,11603980,11341831,9244675⟩, ⟨11641414,9805850,11407375,11603981,11341831,9244675⟩, ⟨11641415,6967321,11636750,11603982,11341832,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_17 : dw_0_17.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_17 : checkF6List 68 dw_0_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_18 : List DelWit6 := [⟨11641416,11640859,11636751,11603983,11341832,9244674⟩, ⟨11641417,5132302,11407369,11603982,11055107,9244675⟩, ⟨11641418,9089042,11407374,11603983,11055107,9244675⟩, ⟨11641419,11640860,11407370,11603982,11112455,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_18 : dw_0_18.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_18 : checkF6List 72 dw_0_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_19 : List DelWit6 := [⟨11641420,5132311,7651338,11603982,11341832,9244675⟩, ⟨11641421,11640861,11407375,11603983,11341832,9244675⟩, ⟨11641422,9261060,11407369,11145225,10854401,9244676⟩, ⟨11641423,9805840,11407371,11145227,10854401,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_19 : dw_0_19.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_19 : checkF6List 76 dw_0_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_20 : List DelWit6 := [⟨11641424,9261064,11407374,11145230,10854401,9244676⟩, ⟨11641425,6967313,11407370,11145225,11313154,9244676⟩, ⟨11641426,9805844,11407372,11145227,11313154,9244676⟩, ⟨11641427,6967307,7651338,11145225,11313155,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_20 : dw_0_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_20 : checkF6List 80 dw_0_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_21 : List DelWit6 := [⟨11641428,9347092,11407373,11145227,11313155,9244676⟩, ⟨11641429,9347091,11407375,11145230,11313155,9244676⟩, ⟨11641430,6995993,11407370,11145226,11341830,9244676⟩, ⟨11641431,9805851,11407372,11145228,11341830,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_21 : dw_0_21.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_21 : checkF6List 84 dw_0_21 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_22 : List DelWit6 := [⟨11641432,5160983,7651338,11145226,11341831,9244676⟩, ⟨11641433,9805853,11407373,11145228,11341831,9244676⟩, ⟨11641434,6995989,7651338,5554186,11341832,9244676⟩, ⟨11641435,11640862,11407373,11145229,11341832,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_22 : dw_0_22.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_22 : checkF6List 88 dw_0_22 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_23 : List DelWit6 := [⟨11641436,9805854,11407375,11145231,11341832,9244676⟩, ⟨11641437,9261061,11636745,11603977,11341833,9244677⟩, ⟨11641438,9261074,11636746,11603978,11341833,9244677⟩, ⟨11641439,9261068,9744394,9740298,11341833,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_23 : dw_0_23.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_23 : checkF6List 92 dw_0_23 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_24 : List DelWit6 := [⟨11641440,7426067,11636747,11603977,11341834,9244677⟩, ⟨11641441,9347098,11636748,11603978,11341834,9244677⟩, ⟨11641442,7512088,11636749,9740298,11341834,9244677⟩, ⟨11641443,7426061,11636750,11603977,7643146,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_24 : dw_0_24.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_24 : checkF6List 96 dw_0_24 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_25 : List DelWit6 := [⟨11641444,9347094,11636751,9740298,7643146,9244677⟩, ⟨11641445,5361684,11636745,11603979,11341835,9244677⟩, ⟨11641446,5419037,11636746,11603980,11341835,9244677⟩, ⟨11641447,5419035,9744394,11603981,11341835,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_25 : dw_0_25.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_25 : checkF6List 100 dw_0_25 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_26 : List DelWit6 := [⟨11641448,6995998,11636747,11603979,11341836,9244677⟩, ⟨11641449,11640863,11636748,11603980,11341836,9244677⟩, ⟨11641450,9805855,11636749,11603981,11341836,9244677⟩, ⟨11641451,5132317,11636750,11603979,11341837,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_26 : dw_0_26.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_26 : checkF6List 104 dw_0_26 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_27 : List DelWit6 := [⟨11641452,9347103,11636751,11603981,11341837,9244677⟩, ⟨11641453,5361679,11636745,11603982,11341838,9244677⟩, ⟨11641454,5361688,9744394,11603983,11341838,9244677⟩, ⟨11641455,6967322,11636750,11603982,11341839,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_27 : dw_0_27.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_27 : checkF6List 108 dw_0_27 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_28 : List DelWit6 := [⟨11641456,9261087,11636751,11603983,11341839,9244677⟩, ⟨11641457,11640848,11636752,11603984,11341840,9244672⟩, ⟨11641458,11640849,11636753,11059204,11055112,9244673⟩, ⟨11641459,11640850,11636754,11059208,11055112,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_28 : dw_0_28.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_28 : checkF6List 112 dw_0_28 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_29 : List DelWit6 := [⟨11641460,11640851,11636755,11603984,11055112,9244673⟩, ⟨11641461,6995985,6733841,11059204,11341840,9244673⟩, ⟨11641462,11640852,11636756,11603984,11341840,9244673⟩, ⟨11641463,11640853,11636753,11603985,10854407,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_29 : dw_0_29.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_29 : checkF6List 116 dw_0_29 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_30 : List DelWit6 := [⟨11641464,11640854,11636754,11603986,10854407,9244674⟩, ⟨11641465,9805846,11636755,11603987,10854407,9244674⟩, ⟨11641466,11640855,6733841,11603985,11313160,9244674⟩, ⟨11641467,11640856,11636756,11603987,11313160,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_30 : dw_0_30.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_30 : checkF6List 120 dw_0_30 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_31 : List DelWit6 := [⟨11641468,9777169,6733833,11603985,10825731,9244675⟩, ⟨11641469,9777171,11407377,11603986,10825731,9244675⟩, ⟨11641470,9805847,6733838,11603985,10854407,9244675⟩, ⟨11641471,9805848,11407378,11603986,10854407,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_31 : dw_0_31.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_31 : checkF6List 124 dw_0_31 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_32 : List DelWit6 := [⟨11641472,11640857,6733835,11603985,11313160,9244675⟩, ⟨11641473,11640858,11407379,11603986,11313160,9244675⟩, ⟨11641474,9805850,11407380,11603987,11313160,9244675⟩, ⟨11641475,6967321,6733841,4636689,11341840,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_32 : dw_0_32.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_32 : checkF6List 128 dw_0_32 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_33 : List DelWit6 := [⟨11641476,11640859,11636756,11603988,11341840,9244674⟩, ⟨11641477,5132302,6733833,4636689,11055108,9244675⟩, ⟨11641478,9089042,8826897,11603988,11055108,9244675⟩, ⟨11641479,11640860,6733838,4636689,11055112,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_33 : dw_0_33.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_33 : checkF6List 132 dw_0_33 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_34 : List DelWit6 := [⟨11641480,5132311,6733835,4636689,11341840,9244675⟩, ⟨11641481,11640861,11407380,11603988,11341840,9244675⟩, ⟨11641482,6967307,6733835,4636681,11313156,9244676⟩, ⟨11641483,9347092,11407379,11145233,11313156,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_34 : dw_0_34.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_34 : checkF6List 136 dw_0_34 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_35 : List DelWit6 := [⟨11641484,6995993,6733838,4636686,10854407,9244676⟩, ⟨11641485,9805851,11407378,11145234,10854407,9244676⟩, ⟨11641486,5160983,6733835,4636686,11313160,9244676⟩, ⟨11641487,9805853,11407379,11145234,11313160,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_35 : dw_0_35.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_35 : checkF6List 140 dw_0_35 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_36 : List DelWit6 := [⟨11641488,6995989,6733835,4636683,11341840,9244676⟩, ⟨11641489,11640862,11407379,11145235,11341840,9244676⟩, ⟨11641490,9805854,11407380,11145236,11341840,9244676⟩, ⟨11641491,9261074,8826894,8822798,6725641,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_36 : dw_0_36.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_36 : checkF6List 144 dw_0_36 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_37 : List DelWit6 := [⟨11641492,9261068,8826891,8822795,6725641,9244677⟩, ⟨11641493,7426067,11636753,8822793,6725646,9244677⟩, ⟨11641494,9347098,11636754,8822798,6725646,9244677⟩, ⟨11641495,7512088,11636755,8822795,6725646,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_37 : dw_0_37.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_37 : checkF6List 148 dw_0_37 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_38 : List DelWit6 := [⟨11641496,7426061,6733841,8822793,6725643,9244677⟩, ⟨11641497,9347094,11636756,8822795,6725643,9244677⟩, ⟨11641498,5361684,8826889,11603985,11341841,9244677⟩, ⟨11641499,5419037,8826894,11603986,11341841,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_38 : dw_0_38.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_38 : checkF6List 152 dw_0_38 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_39 : List DelWit6 := [⟨11641500,5419035,8826891,11603987,11341841,9244677⟩, ⟨11641501,6995998,11636753,11603985,11341842,9244677⟩, ⟨11641502,11640863,11636754,11603986,11341842,9244677⟩, ⟨11641503,9805855,11636755,11603987,11341842,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_39 : dw_0_39.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_39 : checkF6List 156 dw_0_39 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_0_40 : List DelWit6 := [⟨11641504,5132317,6733841,11603985,11341843,9244677⟩, ⟨11641505,9347103,11636756,11603987,11341843,9244677⟩, ⟨11641506,5361679,8826889,4636689,4632593,9244677⟩, ⟨11641507,5361688,8826891,11603988,4632593,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_0_40 : dw_0_40.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_0_40 : checkF6List 160 dw_0_40 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_0 (j : Fin 6583) (hlo : 0 ≤ j.val) (hhi : j.val < 164) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 4 then
    exact checkF6List_sound_off f6_ok_0_0 (by omega) (by rw [dw_len_0_0]; omega)
  else
  if hc1 : j.val < 8 then
    exact checkF6List_sound_off f6_ok_0_1 (by omega) (by rw [dw_len_0_1]; omega)
  else
  if hc2 : j.val < 12 then
    exact checkF6List_sound_off f6_ok_0_2 (by omega) (by rw [dw_len_0_2]; omega)
  else
  if hc3 : j.val < 16 then
    exact checkF6List_sound_off f6_ok_0_3 (by omega) (by rw [dw_len_0_3]; omega)
  else
  if hc4 : j.val < 20 then
    exact checkF6List_sound_off f6_ok_0_4 (by omega) (by rw [dw_len_0_4]; omega)
  else
  if hc5 : j.val < 24 then
    exact checkF6List_sound_off f6_ok_0_5 (by omega) (by rw [dw_len_0_5]; omega)
  else
  if hc6 : j.val < 28 then
    exact checkF6List_sound_off f6_ok_0_6 (by omega) (by rw [dw_len_0_6]; omega)
  else
  if hc7 : j.val < 32 then
    exact checkF6List_sound_off f6_ok_0_7 (by omega) (by rw [dw_len_0_7]; omega)
  else
  if hc8 : j.val < 36 then
    exact checkF6List_sound_off f6_ok_0_8 (by omega) (by rw [dw_len_0_8]; omega)
  else
  if hc9 : j.val < 40 then
    exact checkF6List_sound_off f6_ok_0_9 (by omega) (by rw [dw_len_0_9]; omega)
  else
  if hc10 : j.val < 44 then
    exact checkF6List_sound_off f6_ok_0_10 (by omega) (by rw [dw_len_0_10]; omega)
  else
  if hc11 : j.val < 48 then
    exact checkF6List_sound_off f6_ok_0_11 (by omega) (by rw [dw_len_0_11]; omega)
  else
  if hc12 : j.val < 52 then
    exact checkF6List_sound_off f6_ok_0_12 (by omega) (by rw [dw_len_0_12]; omega)
  else
  if hc13 : j.val < 56 then
    exact checkF6List_sound_off f6_ok_0_13 (by omega) (by rw [dw_len_0_13]; omega)
  else
  if hc14 : j.val < 60 then
    exact checkF6List_sound_off f6_ok_0_14 (by omega) (by rw [dw_len_0_14]; omega)
  else
  if hc15 : j.val < 64 then
    exact checkF6List_sound_off f6_ok_0_15 (by omega) (by rw [dw_len_0_15]; omega)
  else
  if hc16 : j.val < 68 then
    exact checkF6List_sound_off f6_ok_0_16 (by omega) (by rw [dw_len_0_16]; omega)
  else
  if hc17 : j.val < 72 then
    exact checkF6List_sound_off f6_ok_0_17 (by omega) (by rw [dw_len_0_17]; omega)
  else
  if hc18 : j.val < 76 then
    exact checkF6List_sound_off f6_ok_0_18 (by omega) (by rw [dw_len_0_18]; omega)
  else
  if hc19 : j.val < 80 then
    exact checkF6List_sound_off f6_ok_0_19 (by omega) (by rw [dw_len_0_19]; omega)
  else
  if hc20 : j.val < 84 then
    exact checkF6List_sound_off f6_ok_0_20 (by omega) (by rw [dw_len_0_20]; omega)
  else
  if hc21 : j.val < 88 then
    exact checkF6List_sound_off f6_ok_0_21 (by omega) (by rw [dw_len_0_21]; omega)
  else
  if hc22 : j.val < 92 then
    exact checkF6List_sound_off f6_ok_0_22 (by omega) (by rw [dw_len_0_22]; omega)
  else
  if hc23 : j.val < 96 then
    exact checkF6List_sound_off f6_ok_0_23 (by omega) (by rw [dw_len_0_23]; omega)
  else
  if hc24 : j.val < 100 then
    exact checkF6List_sound_off f6_ok_0_24 (by omega) (by rw [dw_len_0_24]; omega)
  else
  if hc25 : j.val < 104 then
    exact checkF6List_sound_off f6_ok_0_25 (by omega) (by rw [dw_len_0_25]; omega)
  else
  if hc26 : j.val < 108 then
    exact checkF6List_sound_off f6_ok_0_26 (by omega) (by rw [dw_len_0_26]; omega)
  else
  if hc27 : j.val < 112 then
    exact checkF6List_sound_off f6_ok_0_27 (by omega) (by rw [dw_len_0_27]; omega)
  else
  if hc28 : j.val < 116 then
    exact checkF6List_sound_off f6_ok_0_28 (by omega) (by rw [dw_len_0_28]; omega)
  else
  if hc29 : j.val < 120 then
    exact checkF6List_sound_off f6_ok_0_29 (by omega) (by rw [dw_len_0_29]; omega)
  else
  if hc30 : j.val < 124 then
    exact checkF6List_sound_off f6_ok_0_30 (by omega) (by rw [dw_len_0_30]; omega)
  else
  if hc31 : j.val < 128 then
    exact checkF6List_sound_off f6_ok_0_31 (by omega) (by rw [dw_len_0_31]; omega)
  else
  if hc32 : j.val < 132 then
    exact checkF6List_sound_off f6_ok_0_32 (by omega) (by rw [dw_len_0_32]; omega)
  else
  if hc33 : j.val < 136 then
    exact checkF6List_sound_off f6_ok_0_33 (by omega) (by rw [dw_len_0_33]; omega)
  else
  if hc34 : j.val < 140 then
    exact checkF6List_sound_off f6_ok_0_34 (by omega) (by rw [dw_len_0_34]; omega)
  else
  if hc35 : j.val < 144 then
    exact checkF6List_sound_off f6_ok_0_35 (by omega) (by rw [dw_len_0_35]; omega)
  else
  if hc36 : j.val < 148 then
    exact checkF6List_sound_off f6_ok_0_36 (by omega) (by rw [dw_len_0_36]; omega)
  else
  if hc37 : j.val < 152 then
    exact checkF6List_sound_off f6_ok_0_37 (by omega) (by rw [dw_len_0_37]; omega)
  else
  if hc38 : j.val < 156 then
    exact checkF6List_sound_off f6_ok_0_38 (by omega) (by rw [dw_len_0_38]; omega)
  else
  if hc39 : j.val < 160 then
    exact checkF6List_sound_off f6_ok_0_39 (by omega) (by rw [dw_len_0_39]; omega)
  else
  exact checkF6List_sound_off f6_ok_0_40 (by omega) (by rw [dw_len_0_40]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_0 : List DelWit6 := [⟨11641508,6967322,6733841,4636689,11341844,9244677⟩, ⟨11641509,9261087,11636756,11603988,11341844,9244677⟩, ⟨11641510,11640853,11636757,11603989,11341830,9244678⟩, ⟨11641511,11640854,11636758,11603990,11341830,9244678⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_0 : dw_1_0.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_0 : checkF6List 164 dw_1_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_1 : List DelWit6 := [⟨11641512,11640855,11636759,11603989,11341831,9244678⟩, ⟨11641513,11640856,11636760,9768982,11341831,9244678⟩, ⟨11641514,11640857,11636761,11603989,11341831,9244679⟩, ⟨11641515,11640858,11636762,11603990,11341831,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_1 : dw_1_1.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_1 : checkF6List 168 dw_1_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_2 : List DelWit6 := [⟨11641516,6967321,11636759,11603991,11341832,9244678⟩, ⟨11641517,11640859,11636760,11603992,11341832,9244678⟩, ⟨11641518,11640860,9801751,11603991,11112455,9244679⟩, ⟨11641519,5132311,11636761,11603991,11341832,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_2 : dw_1_2.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_2 : checkF6List 172 dw_1_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_3 : List DelWit6 := [⟨11641520,11640861,9801754,11603992,11341832,9244679⟩, ⟨11641521,6995989,11636761,11603993,11341832,9244680⟩, ⟨11641522,11640862,11636762,11603994,11341832,9244680⟩, ⟨11641523,11354124,11579404,11575308,11341836,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_3 : dw_1_3.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_3 : checkF6List 176 dw_1_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_4 : List DelWit6 := [⟨11641524,11354130,11579405,11575309,11341836,9244681⟩, ⟨11641525,11354131,11579411,11575309,11341837,9244681⟩, ⟨11641526,7684113,9744395,11575307,11341835,9244682⟩, ⟨11641527,7741463,9744397,11575308,11341835,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_4 : dw_1_4.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_4 : checkF6List 180 dw_1_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_5 : List DelWit6 := [⟨11641528,11411481,9744396,11575309,11341835,9244682⟩, ⟨11641529,7684115,11636757,11575307,11341836,9244682⟩, ⟨11641530,7741464,11636758,11575308,11341836,9244682⟩, ⟨11641531,11411482,9801750,11575309,11341836,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_5 : dw_1_5.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_5 : checkF6List 184 dw_1_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_6 : List DelWit6 := [⟨11641532,7684114,11636759,11575307,11341837,9244682⟩, ⟨11641533,7741466,11636760,11575309,11341837,9244682⟩, ⟨11641534,11354127,11579410,11575314,11341839,9244681⟩, ⟨11641535,11354132,11579411,11575315,11341839,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_6 : dw_1_6.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_6 : checkF6List 188 dw_1_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_7 : List DelWit6 := [⟨11641536,5361678,9744395,11575313,11341838,9244682⟩, ⟨11641537,11411484,9744397,11575314,11341838,9244682⟩, ⟨11641538,5361687,9744396,11575315,11341838,9244682⟩, ⟨11641539,6995986,11636759,11575313,11341839,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_7 : dw_1_7.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_7 : checkF6List 192 dw_1_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_8 : List DelWit6 := [⟨11641540,11411485,11636760,11575315,11341839,9244682⟩, ⟨11641541,6995978,9744401,11575313,11341838,7381002⟩, ⟨11641542,11354135,9744403,11575314,11341838,7381002⟩, ⟨11641543,9031705,9744402,11575315,11341838,7381002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_8 : dw_1_8.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_8 : checkF6List 196 dw_1_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_9 : List DelWit6 := [⟨11641544,6995980,11636761,11575313,11341839,7381002⟩, ⟨11641545,11354136,11636762,11575314,11341839,7381002⟩, ⟨11641546,11411483,9801754,11575315,11341839,7381002⟩, ⟨11641547,5619732,11579403,11603989,11341836,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_9 : dw_1_9.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_9 : checkF6List 200 dw_1_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_10 : List DelWit6 := [⟨11641548,5648411,11579404,11603990,11341836,9244683⟩, ⟨11641549,5648413,11579405,9768982,11341836,9244683⟩, ⟨11641550,5160980,11579409,11603989,11341837,9244683⟩, ⟨11641551,5619741,11579410,11603990,11341837,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_10 : dw_1_10.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_10 : checkF6List 204 dw_1_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_11 : List DelWit6 := [⟨11641552,11153438,11579411,9768982,11341837,9244683⟩, ⟨11641553,6995998,11636757,11603989,11341836,9244684⟩, ⟨11641554,11640863,11636758,11603990,11341836,9244684⟩, ⟨11641555,5132317,11636759,11603989,11341837,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_11 : dw_1_11.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_11 : checkF6List 208 dw_1_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_12 : List DelWit6 := [⟨11641556,9347103,11636760,9768982,11341837,9244684⟩, ⟨11641557,5160987,11636761,11603989,11341837,9244685⟩, ⟨11641558,7741471,11636762,11603990,11341837,9244685⟩, ⟨11641559,5160979,11579409,11603991,11341839,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_12 : dw_1_12.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_12 : checkF6List 212 dw_1_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_13 : List DelWit6 := [⟨11641560,5648414,11579411,11603992,11341839,9244683⟩, ⟨11641561,5361679,9744395,11603991,11341838,9244684⟩, ⟨11641562,5361688,9744396,11603992,11341838,9244684⟩, ⟨11641563,6967322,11636759,11603991,11341839,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_13 : dw_1_13.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_13 : checkF6List 216 dw_1_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_14 : List DelWit6 := [⟨11641564,9261087,11636760,11603992,11341839,9244684⟩, ⟨11641565,5132303,9744401,11603991,11341838,9244685⟩, ⟨11641566,9031706,9744402,11603992,11341838,9244685⟩, ⟨11641567,5132312,11636761,11603991,11341839,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_14 : dw_1_14.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_14 : checkF6List 220 dw_1_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_15 : List DelWit6 := [⟨11641568,7426079,9801754,11603992,11341839,9244685⟩, ⟨11641569,5160973,11579409,11603993,11341839,9244686⟩, ⟨11641570,5619738,11579410,11603994,11341839,9244686⟩, ⟨11641571,11124765,11579411,9768986,11341839,9244686⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_15 : dw_1_15.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_15 : checkF6List 224 dw_1_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_16 : List DelWit6 := [⟨11641572,6995990,11636761,11603993,11341839,9244687⟩, ⟨11641573,6995999,11636762,11603994,11341839,9244687⟩, ⟨11641574,6967321,6705177,4608025,11341840,9244678⟩, ⟨11641575,11640859,11636763,11603995,11341840,9244678⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_16 : dw_1_16.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_16 : checkF6List 228 dw_1_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_17 : List DelWit6 := [⟨11641576,11640860,11636764,4608025,11055112,9244679⟩, ⟨11641577,5132311,3035159,4608025,11341840,9244679⟩, ⟨11641578,11640861,11636765,11603995,11341840,9244679⟩, ⟨11641579,5160983,3035159,11603996,11313160,9244680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_17 : dw_1_17.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_17 : checkF6List 232 dw_1_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_18 : List DelWit6 := [⟨11641580,6995989,3035159,2773015,11341840,9244680⟩, ⟨11641581,9805854,11636765,11603997,11341840,9244680⟩, ⟨11641582,11354132,11579412,11575316,11341844,9244681⟩, ⟨11641583,5361687,8826892,11575316,4632593,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_18 : dw_1_18.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_18 : checkF6List 236 dw_1_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_19 : List DelWit6 := [⟨11641584,6995986,6705177,2801681,11341844,9244682⟩, ⟨11641585,11411485,11636763,11575316,11341844,9244682⟩, ⟨11641586,5619732,11579406,11575319,11341842,9244683⟩, ⟨11641587,5648413,11579407,11575320,11341842,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_19 : dw_1_19.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_19 : checkF6List 240 dw_1_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_20 : List DelWit6 := [⟨11641588,5160980,3063825,11575319,11341843,9244683⟩, ⟨11641589,11153438,11579412,11575320,11341843,9244683⟩, ⟨11641590,5419035,8826892,11575320,11341841,9244684⟩, ⟨11641591,6995998,11579415,11575319,11341842,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_20 : dw_1_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_20 : checkF6List 244 dw_1_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_21 : List DelWit6 := [⟨11641592,9805855,11579416,11575320,11341842,9244684⟩, ⟨11641593,5132317,6705177,11575319,11341843,9244684⟩, ⟨11641594,9347103,11636763,11575320,11341843,9244684⟩, ⟨11641595,5132308,3035150,11575319,11341841,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_21 : dw_1_21.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_21 : checkF6List 248 dw_1_21 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_22 : List DelWit6 := [⟨11641596,5361693,8826898,11575320,11341841,9244685⟩, ⟨11641597,5160989,11636764,11575319,11341842,9244685⟩, ⟨11641598,5160987,3035159,11575319,11341843,9244685⟩, ⟨11641599,7512095,11636765,11575320,11341843,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_22 : dw_1_22.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_22 : checkF6List 252 dw_1_22 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_23 : List DelWit6 := [⟨11641600,5160979,3063825,4608025,11341844,9244683⟩, ⟨11641601,5648414,11579412,11603995,11341844,9244683⟩, ⟨11641602,6967322,6705177,4608025,11341844,9244684⟩, ⟨11641603,9261087,11636763,11603995,11341844,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_23 : dw_1_23.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_23 : checkF6List 256 dw_1_23 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_24 : List DelWit6 := [⟨11641604,9031706,8826898,11603995,4632593,9244685⟩, ⟨11641605,5132312,3035159,4608025,11341844,9244685⟩, ⟨11641606,7426079,11636765,11603995,11341844,9244685⟩, ⟨11641607,5619726,11579406,2773006,6725646,9244686⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_24 : dw_1_24.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_24 : checkF6List 260 dw_1_24 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_25 : List DelWit6 := [⟨11641608,9347100,11579407,8822802,6725646,9244686⟩, ⟨11641609,5160975,3063825,11603996,11341843,9244686⟩, ⟨11641610,6995994,11636764,11603996,11341842,9244687⟩, ⟨11641611,5160984,3035159,11603996,11341843,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_25 : dw_1_25.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_25 : checkF6List 264 dw_1_25 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_26 : List DelWit6 := [⟨11641612,11124765,11579412,11603997,11341844,9244686⟩, ⟨11641613,5361690,8826898,11603997,4632593,9244687⟩, ⟨11641614,6995990,3035159,2773015,11341844,9244687⟩, ⟨11641615,6967327,11636765,11603997,11341844,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_26 : dw_1_26.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_26 : checkF6List 268 dw_1_26 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_27 : List DelWit6 := [⟨11641616,6995989,6733845,4636693,11341840,9244688⟩, ⟨11641617,11640862,11636766,11603998,11341840,9244688⟩, ⟨11641618,5619741,10891283,11575322,11341843,9244689⟩, ⟨11641619,11153438,10891284,9740314,11341843,9244689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_27 : dw_1_27.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_27 : checkF6List 272 dw_1_27 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_28 : List DelWit6 := [⟨11641620,6995998,11579417,11575321,11341842,9244690⟩, ⟨11641621,11640863,11579418,11575322,11341842,9244690⟩, ⟨11641622,5132317,6705175,11575321,11341843,9244690⟩, ⟨11641623,9347103,11579421,9740314,11341843,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_28 : dw_1_28.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_28 : checkF6List 276 dw_1_28 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_29 : List DelWit6 := [⟨11641624,5160987,6733845,11575321,11341843,9244691⟩, ⟨11641625,7741471,11636766,11575322,11341843,9244691⟩, ⟨11641626,5648414,10891284,11575325,11341844,9244689⟩, ⟨11641627,6967322,6705175,4608023,11341844,9244690⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_29 : dw_1_29.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_29 : checkF6List 280 dw_1_29 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_30 : List DelWit6 := [⟨11641628,9261087,11579421,11575325,11341844,9244690⟩, ⟨11641629,5132312,6733845,4608023,11341844,9244691⟩, ⟨11641630,7426079,9801758,11575325,11341844,9244691⟩, ⟨11641631,6995990,6733845,4636693,11341844,9244692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_30 : dw_1_30.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_30 : checkF6List 284 dw_1_30 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_31 : List DelWit6 := [⟨11641632,6995999,11636766,11603998,11341844,9244692⟩, ⟨11641633,5648411,3551259,11603990,11341846,9244693⟩, ⟨11641634,5648413,3551261,9768982,11341846,9244693⟩, ⟨11641635,11153438,10891294,9768982,7671830,9244693⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_31 : dw_1_31.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_31 : checkF6List 288 dw_1_31 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_32 : List DelWit6 := [⟨11641636,11640863,11636767,11603990,11341846,9244694⟩, ⟨11641637,5648414,10891294,11603992,11341848,9244693⟩, ⟨11641638,5361688,3321883,11603992,11341847,9244694⟩, ⟨11641639,6967322,3035165,11603991,11341848,9244694⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_32 : dw_1_32.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_32 : checkF6List 292 dw_1_32 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_33 : List DelWit6 := [⟨11641640,9261087,9343007,11603992,11341848,9244694⟩, ⟨11641641,5619738,3522589,11603994,11341848,9244695⟩, ⟨11641642,11124765,10891294,9768986,11341848,9244695⟩, ⟨11641643,6995990,3063835,11603993,11341848,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_33 : dw_1_33.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_33 : checkF6List 296 dw_1_33 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_34 : List DelWit6 := [⟨11641644,6995999,7737375,11603994,11341848,9244696⟩, ⟨11641645,5648406,3551259,11603994,11341850,9244697⟩, ⟨11641646,11153432,3551261,9768986,11341850,9244697⟩, ⟨11641647,11153435,10891294,9768986,7671834,9244697⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_34 : dw_1_34.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_34 : checkF6List 300 dw_1_34 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_35 : List DelWit6 := [⟨11641648,5648415,11636767,11603994,11341850,9244698⟩, ⟨11641649,5648414,3551262,11603995,11341851,9244693⟩, ⟨11641650,9261087,9228319,11603995,11341851,9244694⟩, ⟨11641651,5160984,3035160,11603996,11313176,9244696⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_35 : dw_1_35.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_35 : checkF6List 304 dw_1_35 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_36 : List DelWit6 := [⟨11641652,11124765,3551262,11603997,11341851,9244695⟩, ⟨11641653,6967327,7393311,11603997,11341851,9244696⟩, ⟨11641654,11153435,3551262,11603997,11341853,9244697⟩, ⟨11641655,5361695,9228319,11603997,11341853,9244698⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_36 : dw_1_36.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_36 : checkF6List 308 dw_1_36 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_37 : List DelWit6 := [⟨11641656,6995999,6733855,11603998,11341851,9244699⟩, ⟨11641657,11153437,10862621,11575325,11341853,9244700⟩, ⟨11641658,5160991,6733855,11603998,11341853,9244701⟩, ⟨11641659,5648415,3551263,11603998,11341854,9244702⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_37 : dw_1_37.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_37 : checkF6List 312 dw_1_37 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_38 : List DelWit6 := [⟨11641660,11640863,11636767,11603999,11341855,9244703⟩, ⟨11641376,11640864,11636768,11604000,11341856,9244672⟩, ⟨11641377,11640865,11636769,11604001,11341856,9244672⟩, ⟨11641378,11640866,11636770,11604001,11341857,9244672⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_38 : dw_1_38.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_38 : checkF6List 316 dw_1_38 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_39 : List DelWit6 := [⟨11641379,11640867,11636771,11044870,11044358,9244673⟩, ⟨11641380,11640868,11636772,11604000,11044358,9244673⟩, ⟨11641381,11640869,11636773,11604001,11044358,9244673⟩, ⟨11641382,11640870,11636774,11044870,11341856,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_39 : dw_1_39.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_39 : checkF6List 320 dw_1_39 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_40 : List DelWit6 := [⟨11641383,11640871,11636775,11604000,11341856,9244673⟩, ⟨11641384,11640872,11636776,11604001,11341856,9244673⟩, ⟨11641385,11640873,11636777,11044870,11341857,9244673⟩, ⟨11641386,11640874,11636778,11604001,11341857,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_40 : dw_1_40.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_40 : checkF6List 324 dw_1_40 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_1_41 : List DelWit6 := [⟨11641387,11640875,11636770,11604002,11341858,9244672⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_1_41 : dw_1_41.length = 1 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_1_41 : checkF6List 328 dw_1_41 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_1 (j : Fin 6583) (hlo : 164 ≤ j.val) (hhi : j.val < 329) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 168 then
    exact checkF6List_sound_off f6_ok_1_0 (by omega) (by rw [dw_len_1_0]; omega)
  else
  if hc1 : j.val < 172 then
    exact checkF6List_sound_off f6_ok_1_1 (by omega) (by rw [dw_len_1_1]; omega)
  else
  if hc2 : j.val < 176 then
    exact checkF6List_sound_off f6_ok_1_2 (by omega) (by rw [dw_len_1_2]; omega)
  else
  if hc3 : j.val < 180 then
    exact checkF6List_sound_off f6_ok_1_3 (by omega) (by rw [dw_len_1_3]; omega)
  else
  if hc4 : j.val < 184 then
    exact checkF6List_sound_off f6_ok_1_4 (by omega) (by rw [dw_len_1_4]; omega)
  else
  if hc5 : j.val < 188 then
    exact checkF6List_sound_off f6_ok_1_5 (by omega) (by rw [dw_len_1_5]; omega)
  else
  if hc6 : j.val < 192 then
    exact checkF6List_sound_off f6_ok_1_6 (by omega) (by rw [dw_len_1_6]; omega)
  else
  if hc7 : j.val < 196 then
    exact checkF6List_sound_off f6_ok_1_7 (by omega) (by rw [dw_len_1_7]; omega)
  else
  if hc8 : j.val < 200 then
    exact checkF6List_sound_off f6_ok_1_8 (by omega) (by rw [dw_len_1_8]; omega)
  else
  if hc9 : j.val < 204 then
    exact checkF6List_sound_off f6_ok_1_9 (by omega) (by rw [dw_len_1_9]; omega)
  else
  if hc10 : j.val < 208 then
    exact checkF6List_sound_off f6_ok_1_10 (by omega) (by rw [dw_len_1_10]; omega)
  else
  if hc11 : j.val < 212 then
    exact checkF6List_sound_off f6_ok_1_11 (by omega) (by rw [dw_len_1_11]; omega)
  else
  if hc12 : j.val < 216 then
    exact checkF6List_sound_off f6_ok_1_12 (by omega) (by rw [dw_len_1_12]; omega)
  else
  if hc13 : j.val < 220 then
    exact checkF6List_sound_off f6_ok_1_13 (by omega) (by rw [dw_len_1_13]; omega)
  else
  if hc14 : j.val < 224 then
    exact checkF6List_sound_off f6_ok_1_14 (by omega) (by rw [dw_len_1_14]; omega)
  else
  if hc15 : j.val < 228 then
    exact checkF6List_sound_off f6_ok_1_15 (by omega) (by rw [dw_len_1_15]; omega)
  else
  if hc16 : j.val < 232 then
    exact checkF6List_sound_off f6_ok_1_16 (by omega) (by rw [dw_len_1_16]; omega)
  else
  if hc17 : j.val < 236 then
    exact checkF6List_sound_off f6_ok_1_17 (by omega) (by rw [dw_len_1_17]; omega)
  else
  if hc18 : j.val < 240 then
    exact checkF6List_sound_off f6_ok_1_18 (by omega) (by rw [dw_len_1_18]; omega)
  else
  if hc19 : j.val < 244 then
    exact checkF6List_sound_off f6_ok_1_19 (by omega) (by rw [dw_len_1_19]; omega)
  else
  if hc20 : j.val < 248 then
    exact checkF6List_sound_off f6_ok_1_20 (by omega) (by rw [dw_len_1_20]; omega)
  else
  if hc21 : j.val < 252 then
    exact checkF6List_sound_off f6_ok_1_21 (by omega) (by rw [dw_len_1_21]; omega)
  else
  if hc22 : j.val < 256 then
    exact checkF6List_sound_off f6_ok_1_22 (by omega) (by rw [dw_len_1_22]; omega)
  else
  if hc23 : j.val < 260 then
    exact checkF6List_sound_off f6_ok_1_23 (by omega) (by rw [dw_len_1_23]; omega)
  else
  if hc24 : j.val < 264 then
    exact checkF6List_sound_off f6_ok_1_24 (by omega) (by rw [dw_len_1_24]; omega)
  else
  if hc25 : j.val < 268 then
    exact checkF6List_sound_off f6_ok_1_25 (by omega) (by rw [dw_len_1_25]; omega)
  else
  if hc26 : j.val < 272 then
    exact checkF6List_sound_off f6_ok_1_26 (by omega) (by rw [dw_len_1_26]; omega)
  else
  if hc27 : j.val < 276 then
    exact checkF6List_sound_off f6_ok_1_27 (by omega) (by rw [dw_len_1_27]; omega)
  else
  if hc28 : j.val < 280 then
    exact checkF6List_sound_off f6_ok_1_28 (by omega) (by rw [dw_len_1_28]; omega)
  else
  if hc29 : j.val < 284 then
    exact checkF6List_sound_off f6_ok_1_29 (by omega) (by rw [dw_len_1_29]; omega)
  else
  if hc30 : j.val < 288 then
    exact checkF6List_sound_off f6_ok_1_30 (by omega) (by rw [dw_len_1_30]; omega)
  else
  if hc31 : j.val < 292 then
    exact checkF6List_sound_off f6_ok_1_31 (by omega) (by rw [dw_len_1_31]; omega)
  else
  if hc32 : j.val < 296 then
    exact checkF6List_sound_off f6_ok_1_32 (by omega) (by rw [dw_len_1_32]; omega)
  else
  if hc33 : j.val < 300 then
    exact checkF6List_sound_off f6_ok_1_33 (by omega) (by rw [dw_len_1_33]; omega)
  else
  if hc34 : j.val < 304 then
    exact checkF6List_sound_off f6_ok_1_34 (by omega) (by rw [dw_len_1_34]; omega)
  else
  if hc35 : j.val < 308 then
    exact checkF6List_sound_off f6_ok_1_35 (by omega) (by rw [dw_len_1_35]; omega)
  else
  if hc36 : j.val < 312 then
    exact checkF6List_sound_off f6_ok_1_36 (by omega) (by rw [dw_len_1_36]; omega)
  else
  if hc37 : j.val < 316 then
    exact checkF6List_sound_off f6_ok_1_37 (by omega) (by rw [dw_len_1_37]; omega)
  else
  if hc38 : j.val < 320 then
    exact checkF6List_sound_off f6_ok_1_38 (by omega) (by rw [dw_len_1_38]; omega)
  else
  if hc39 : j.val < 324 then
    exact checkF6List_sound_off f6_ok_1_39 (by omega) (by rw [dw_len_1_39]; omega)
  else
  if hc40 : j.val < 328 then
    exact checkF6List_sound_off f6_ok_1_40 (by omega) (by rw [dw_len_1_40]; omega)
  else
  exact checkF6List_sound_off f6_ok_1_41 (by omega) (by rw [dw_len_1_41]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_0 : List DelWit6 := [⟨11641388,11640876,11636771,11044871,11044359,9244673⟩, ⟨11641389,11640877,11636772,11145249,11044359,9244673⟩, ⟨11641390,11640878,11636773,11604002,11044359,9244673⟩, ⟨11641391,11640879,11636774,11044871,11112481,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_0 : dw_2_0.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_0 : checkF6List 329 dw_2_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_1 : List DelWit6 := [⟨11641392,11640880,11636775,11145249,11112481,9244673⟩, ⟨11641393,11640881,11636776,11604002,11112481,9244673⟩, ⟨11641394,11640882,11636777,11044871,11341858,9244673⟩, ⟨11641395,11640883,11636778,11604002,11341858,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_1 : dw_2_1.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_1 : checkF6List 333 dw_2_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_2 : List DelWit6 := [⟨9745443,9712675,11636771,11604003,10761218,9244674⟩, ⟨9745445,9712677,11636772,11604004,10761218,9244674⟩, ⟨11641396,11640884,11636774,11604003,11305990,9244674⟩, ⟨11641397,11640885,11636775,11604004,11305990,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_2 : dw_2_2.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_2 : checkF6List 337 dw_2_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_3 : List DelWit6 := [⟨9802805,9798709,11636776,11604005,11305990,9244674⟩, ⟨11641398,11640886,11636777,11604003,11305991,9244674⟩, ⟨11641399,11640887,11636778,11604005,11305991,9244674⟩, ⟨9745452,9712684,11407395,11604003,10761218,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_3 : dw_2_3.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_3 : checkF6List 341 dw_2_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_4 : List DelWit6 := [⟨9745454,9712686,11407398,11604004,10761218,9244675⟩, ⟨9745453,9712685,11407401,11604005,10761218,9244675⟩, ⟨9802806,9798710,11407396,11604003,11305990,9244675⟩, ⟨9802807,9798711,11407399,11604004,11305990,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_4 : dw_2_4.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_4 : checkF6List 345 dw_2_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_5 : List DelWit6 := [⟨11641400,11640888,11407397,11604003,11305991,9244675⟩, ⟨11641401,11640889,11407400,11604004,11305991,9244675⟩, ⟨9802809,9798713,11407402,11604005,11305991,9244675⟩, ⟨11641402,11640890,11636774,11604006,11341856,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_5 : dw_2_5.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_5 : checkF6List 349 dw_2_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_6 : List DelWit6 := [⟨11641403,11640891,11636775,11604007,11341856,9244674⟩, ⟨11641404,11640892,11636776,11604008,11341856,9244674⟩, ⟨11641405,11640893,11636777,11604006,11341857,9244674⟩, ⟨11641406,11640894,11636778,11604008,11341857,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_6 : dw_2_6.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_6 : checkF6List 353 dw_2_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_7 : List DelWit6 := [⟨11641407,11640895,11407395,11604006,11044358,9244675⟩, ⟨11641408,11640896,11407398,11604007,11044358,9244675⟩, ⟨11641409,11640897,11407401,11604008,11044358,9244675⟩, ⟨11641410,11640898,11407396,11604006,11341856,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_7 : dw_2_7.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_7 : checkF6List 357 dw_2_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_8 : List DelWit6 := [⟨11641411,11640899,11407399,11604007,11341856,9244675⟩, ⟨11641412,11640900,11407397,11604006,11341857,9244675⟩, ⟨11641413,11640901,11407400,11604007,11341857,9244675⟩, ⟨11641414,11640902,11407402,11604008,11341857,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_8 : dw_2_8.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_8 : checkF6List 361 dw_2_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_9 : List DelWit6 := [⟨11641415,11640903,11636777,11604009,11341858,9244674⟩, ⟨11641416,11640904,11636778,11604010,11341858,9244674⟩, ⟨11641417,11640905,11407395,11604009,11044359,9244675⟩, ⟨11641418,11640906,11407401,11604010,11044359,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_9 : dw_2_9.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_9 : checkF6List 365 dw_2_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_10 : List DelWit6 := [⟨11641419,11640907,11407396,11604009,11112481,9244675⟩, ⟨11641420,11640908,11407397,11604009,11341858,9244675⟩, ⟨11641421,11640909,11407402,11604010,11341858,9244675⟩, ⟨11641422,11640910,11407395,11145251,10761218,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_10 : dw_2_10.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_10 : checkF6List 369 dw_2_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_11 : List DelWit6 := [⟨11641423,11640911,11407398,11145254,10761218,9244676⟩, ⟨11641424,11640912,11407401,11145257,10761218,9244676⟩, ⟨11641425,11640913,11407396,11145251,11305990,9244676⟩, ⟨11641426,11640914,11407399,11145254,11305990,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_11 : dw_2_11.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_11 : checkF6List 373 dw_2_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_12 : List DelWit6 := [⟨11641427,11640915,11407397,11145251,11305991,9244676⟩, ⟨11641428,11640916,11407400,11145254,11305991,9244676⟩, ⟨11641429,11640917,11407402,11145257,11305991,9244676⟩, ⟨11641430,11640918,11407396,11145252,11341856,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_12 : dw_2_12.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_12 : checkF6List 377 dw_2_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_13 : List DelWit6 := [⟨11641431,11640919,11407399,11145255,11341856,9244676⟩, ⟨11641432,11640920,11407397,11145252,11341857,9244676⟩, ⟨11641433,11640921,11407400,11145255,11341857,9244676⟩, ⟨11641434,11640922,11407397,11145253,11341858,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_13 : dw_2_13.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_13 : checkF6List 381 dw_2_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_14 : List DelWit6 := [⟨11641435,11640923,11407400,11145256,11341858,9244676⟩, ⟨11641436,11640924,11407402,11145258,11341858,9244676⟩, ⟨11641437,11640925,11636771,11604003,11341859,9244677⟩, ⟨11641438,11640926,11636772,11604004,11341859,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_14 : dw_2_14.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_14 : checkF6List 385 dw_2_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_15 : List DelWit6 := [⟨11641439,11640927,11636773,11604005,11341859,9244677⟩, ⟨11641440,11640928,11636774,11604003,11341860,9244677⟩, ⟨11641441,11640929,11636775,11604004,11341860,9244677⟩, ⟨11641442,11640930,11636776,11604005,11341860,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_15 : dw_2_15.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_15 : checkF6List 389 dw_2_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_16 : List DelWit6 := [⟨11641443,11640931,11636777,11604003,11341861,9244677⟩, ⟨11641444,11640932,11636778,11604005,11341861,9244677⟩, ⟨11641445,11640933,11636771,11604006,11341862,9244677⟩, ⟨11641446,11640934,11636772,11604007,11341862,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_16 : dw_2_16.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_16 : checkF6List 393 dw_2_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_17 : List DelWit6 := [⟨11641447,11640935,11636773,11604008,11341862,9244677⟩, ⟨11641448,11640936,11636774,11604006,11341863,9244677⟩, ⟨11641449,11640937,11636775,11604007,11341863,9244677⟩, ⟨11641450,11640938,11636776,11604008,11341863,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_17 : dw_2_17.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_17 : checkF6List 397 dw_2_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_18 : List DelWit6 := [⟨11641451,11640939,11636777,11604006,11341864,9244677⟩, ⟨11641452,11640940,11636778,11604008,11341864,9244677⟩, ⟨11641453,11640941,11636771,11604009,11341865,9244677⟩, ⟨11641454,11640942,11636773,11604010,11341865,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_18 : dw_2_18.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_18 : checkF6List 401 dw_2_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_19 : List DelWit6 := [⟨11641455,11640943,11636777,11604009,11341866,9244677⟩, ⟨11641456,11640944,11636778,11604010,11341866,9244677⟩, ⟨11641457,11640875,11636779,11604011,11341867,9244672⟩, ⟨9770574,11640876,11636780,11044872,11044360,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_19 : dw_2_19.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_19 : checkF6List 405 dw_2_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_20 : List DelWit6 := [⟨9770576,11640877,11636781,11059234,11044360,9244673⟩, ⟨9770575,11640878,11636782,11604011,11044360,9244673⟩, ⟨11641458,11640879,11636783,11044872,11055138,9244673⟩, ⟨11641459,11640880,11636784,11059234,11055138,9244673⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_20 : dw_2_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_20 : checkF6List 409 dw_2_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_21 : List DelWit6 := [⟨11641460,11640881,11636785,11604011,11055138,9244673⟩, ⟨11641461,11640882,11636786,11044872,11341867,9244673⟩, ⟨11641462,11640883,11636787,11604011,11341867,9244673⟩, ⟨9745471,11640884,11636783,11604012,10847239,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_21 : dw_2_21.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_21 : checkF6List 413 dw_2_21 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_22 : List DelWit6 := [⟨9745473,11640885,11636784,11604013,10847239,9244674⟩, ⟨9745472,9798709,11636785,11604014,10847239,9244674⟩, ⟨9802833,11640886,11636786,11604012,11305992,9244674⟩, ⟨9802834,11640887,11636787,11604014,11305992,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_22 : dw_2_22.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_22 : checkF6List 417 dw_2_22 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_23 : List DelWit6 := [⟨8827948,9712684,11407404,11604012,10761219,9244675⟩, ⟨8827954,9712686,11407407,11604013,10761219,9244675⟩, ⟨9745481,9798710,11407405,11604012,10847239,9244675⟩, ⟨9745482,9798711,11407408,11604013,10847239,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_23 : dw_2_23.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_23 : checkF6List 421 dw_2_23 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_24 : List DelWit6 := [⟨9802835,11640888,11407406,11604012,11305992,9244675⟩, ⟨9802837,11640889,11407409,11604013,11305992,9244675⟩, ⟨9802836,9798713,11407411,11604014,11305992,9244675⟩, ⟨11641463,11640890,11636783,11604015,10854433,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_24 : dw_2_24.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_24 : checkF6List 425 dw_2_24 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_25 : List DelWit6 := [⟨11641464,11640891,11636784,11604016,10854433,9244674⟩, ⟨11641465,11640892,11636785,11604017,10854433,9244674⟩, ⟨11641466,11640893,11636786,11604015,11313186,9244674⟩, ⟨11641467,11640894,11636787,11604017,11313186,9244674⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_25 : dw_2_25.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_25 : checkF6List 429 dw_2_25 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_26 : List DelWit6 := [⟨11641468,11640895,11407404,11604015,10814983,9244675⟩, ⟨11641469,11640896,11407407,11604016,10814983,9244675⟩, ⟨9741949,11640897,11407410,11604017,10814983,9244675⟩, ⟨11641470,11640898,11407405,11604015,10854433,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_26 : dw_2_26.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_26 : checkF6List 433 dw_2_26 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_27 : List DelWit6 := [⟨11641471,11640899,11407408,11604016,10854433,9244675⟩, ⟨11641472,11640900,11407406,11604015,11313186,9244675⟩, ⟨11641473,11640901,11407409,11604016,11313186,9244675⟩, ⟨11641474,11640902,11407411,11604017,11313186,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_27 : dw_2_27.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_27 : checkF6List 437 dw_2_27 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_28 : List DelWit6 := [⟨11641475,11640903,11636786,11604018,11341867,9244674⟩, ⟨11641476,11640904,11636787,11604019,11341867,9244674⟩, ⟨11641477,11640905,11407404,11604018,11044360,9244675⟩, ⟨11641478,11640906,11407410,11604019,11044360,9244675⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_28 : dw_2_28.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_28 : checkF6List 441 dw_2_28 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_29 : List DelWit6 := [⟨11641479,11640907,11407405,11604018,11055138,9244675⟩, ⟨11641480,11640908,11407406,11604018,11341867,9244675⟩, ⟨11641481,11640909,11407411,11604019,11341867,9244675⟩, ⟨3254862,11640910,11407404,11145260,10761219,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_29 : dw_2_29.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_29 : checkF6List 445 dw_2_29 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_30 : List DelWit6 := [⟨8828021,11640911,11407407,11145263,10761219,9244676⟩, ⟨8828018,11640912,11407410,11145266,10761219,9244676⟩, ⟨9745541,11640913,11407405,11145260,10847239,9244676⟩, ⟨9745542,11640914,11407408,11145263,10847239,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_30 : dw_2_30.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_30 : checkF6List 449 dw_2_30 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_31 : List DelWit6 := [⟨11641482,11640915,11407406,11145260,11305992,9244676⟩, ⟨11641483,11640916,11407409,11145263,11305992,9244676⟩, ⟨9802891,11640917,11407411,11145266,11305992,9244676⟩, ⟨11641484,11640918,11407405,11145261,10854433,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_31 : dw_2_31.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_31 : checkF6List 453 dw_2_31 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_32 : List DelWit6 := [⟨11641485,11640919,11407408,11145264,10854433,9244676⟩, ⟨11641486,11640920,11407406,11145261,11313186,9244676⟩, ⟨11641487,11640921,11407409,11145264,11313186,9244676⟩, ⟨11641488,11640922,11407406,11145262,11341867,9244676⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_32 : dw_2_32.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_32 : checkF6List 457 dw_2_32 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_33 : List DelWit6 := [⟨11641489,11640923,11407409,11145265,11341867,9244676⟩, ⟨11641490,11640924,11407411,11145267,11341867,9244676⟩, ⟨3254877,11640925,11636780,11604012,11341868,9244677⟩, ⟨11641491,11640926,11636781,11604013,11341868,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_33 : dw_2_33.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_33 : checkF6List 461 dw_2_33 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_34 : List DelWit6 := [⟨11641492,11640927,11636782,11604014,11341868,9244677⟩, ⟨11641493,11640928,11636783,11604012,11341869,9244677⟩, ⟨11641494,11640929,11636784,11604013,11341869,9244677⟩, ⟨11641495,11640930,11636785,11604014,11341869,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_34 : dw_2_34.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_34 : checkF6List 465 dw_2_34 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_35 : List DelWit6 := [⟨11641496,11640931,11636786,11604012,11341870,9244677⟩, ⟨11641497,11640932,11636787,11604014,11341870,9244677⟩, ⟨11641498,11640933,11636780,11604015,11341871,9244677⟩, ⟨11641499,11640934,11636781,11604016,11341871,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_35 : dw_2_35.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_35 : checkF6List 469 dw_2_35 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_36 : List DelWit6 := [⟨11641500,11640935,11636782,11604017,11341871,9244677⟩, ⟨11641501,11640936,11636783,11604015,11341872,9244677⟩, ⟨11641502,11640937,11636784,11604016,11341872,9244677⟩, ⟨11641503,11640938,11636785,11604017,11341872,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_36 : dw_2_36.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_36 : checkF6List 473 dw_2_36 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_37 : List DelWit6 := [⟨11641504,11640939,11636786,11604015,11341873,9244677⟩, ⟨11641505,11640940,11636787,11604017,11341873,9244677⟩, ⟨11641506,11640941,11636780,11604018,11341874,9244677⟩, ⟨11641507,11640942,11636782,11604019,11341874,9244677⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_37 : dw_2_37.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_37 : checkF6List 477 dw_2_37 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_38 : List DelWit6 := [⟨11641508,11640943,11636786,11604018,11341875,9244677⟩, ⟨11641509,11640944,11636787,11604019,11341875,9244677⟩, ⟨9806394,11640890,11636788,11604020,11338246,9244678⟩, ⟨9806396,11640891,11636789,11604021,11338246,9244678⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_38 : dw_2_38.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_38 : checkF6List 481 dw_2_38 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_39 : List DelWit6 := [⟨9806402,11640893,11636790,11604020,11338247,9244678⟩, ⟨9806403,11640894,11636791,9765429,11338247,9244678⟩, ⟨9806404,11640900,11636792,11604020,11338247,9244679⟩, ⟨9806406,11640901,11636793,11604021,11338247,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_39 : dw_2_39.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_39 : checkF6List 485 dw_2_39 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_2_40 : List DelWit6 := [⟨9806422,11640903,11636790,11604022,11338248,9244678⟩, ⟨9806423,11640904,11636791,11604023,11338248,9244678⟩, ⟨9777739,11640907,9798198,11604022,11108871,9244679⟩, ⟨9806424,11640908,11636792,11604022,11338248,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_2_40 : dw_2_40.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_2_40 : checkF6List 489 dw_2_40 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_2 (j : Fin 6583) (hlo : 329 ≤ j.val) (hhi : j.val < 493) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 333 then
    exact checkF6List_sound_off f6_ok_2_0 (by omega) (by rw [dw_len_2_0]; omega)
  else
  if hc1 : j.val < 337 then
    exact checkF6List_sound_off f6_ok_2_1 (by omega) (by rw [dw_len_2_1]; omega)
  else
  if hc2 : j.val < 341 then
    exact checkF6List_sound_off f6_ok_2_2 (by omega) (by rw [dw_len_2_2]; omega)
  else
  if hc3 : j.val < 345 then
    exact checkF6List_sound_off f6_ok_2_3 (by omega) (by rw [dw_len_2_3]; omega)
  else
  if hc4 : j.val < 349 then
    exact checkF6List_sound_off f6_ok_2_4 (by omega) (by rw [dw_len_2_4]; omega)
  else
  if hc5 : j.val < 353 then
    exact checkF6List_sound_off f6_ok_2_5 (by omega) (by rw [dw_len_2_5]; omega)
  else
  if hc6 : j.val < 357 then
    exact checkF6List_sound_off f6_ok_2_6 (by omega) (by rw [dw_len_2_6]; omega)
  else
  if hc7 : j.val < 361 then
    exact checkF6List_sound_off f6_ok_2_7 (by omega) (by rw [dw_len_2_7]; omega)
  else
  if hc8 : j.val < 365 then
    exact checkF6List_sound_off f6_ok_2_8 (by omega) (by rw [dw_len_2_8]; omega)
  else
  if hc9 : j.val < 369 then
    exact checkF6List_sound_off f6_ok_2_9 (by omega) (by rw [dw_len_2_9]; omega)
  else
  if hc10 : j.val < 373 then
    exact checkF6List_sound_off f6_ok_2_10 (by omega) (by rw [dw_len_2_10]; omega)
  else
  if hc11 : j.val < 377 then
    exact checkF6List_sound_off f6_ok_2_11 (by omega) (by rw [dw_len_2_11]; omega)
  else
  if hc12 : j.val < 381 then
    exact checkF6List_sound_off f6_ok_2_12 (by omega) (by rw [dw_len_2_12]; omega)
  else
  if hc13 : j.val < 385 then
    exact checkF6List_sound_off f6_ok_2_13 (by omega) (by rw [dw_len_2_13]; omega)
  else
  if hc14 : j.val < 389 then
    exact checkF6List_sound_off f6_ok_2_14 (by omega) (by rw [dw_len_2_14]; omega)
  else
  if hc15 : j.val < 393 then
    exact checkF6List_sound_off f6_ok_2_15 (by omega) (by rw [dw_len_2_15]; omega)
  else
  if hc16 : j.val < 397 then
    exact checkF6List_sound_off f6_ok_2_16 (by omega) (by rw [dw_len_2_16]; omega)
  else
  if hc17 : j.val < 401 then
    exact checkF6List_sound_off f6_ok_2_17 (by omega) (by rw [dw_len_2_17]; omega)
  else
  if hc18 : j.val < 405 then
    exact checkF6List_sound_off f6_ok_2_18 (by omega) (by rw [dw_len_2_18]; omega)
  else
  if hc19 : j.val < 409 then
    exact checkF6List_sound_off f6_ok_2_19 (by omega) (by rw [dw_len_2_19]; omega)
  else
  if hc20 : j.val < 413 then
    exact checkF6List_sound_off f6_ok_2_20 (by omega) (by rw [dw_len_2_20]; omega)
  else
  if hc21 : j.val < 417 then
    exact checkF6List_sound_off f6_ok_2_21 (by omega) (by rw [dw_len_2_21]; omega)
  else
  if hc22 : j.val < 421 then
    exact checkF6List_sound_off f6_ok_2_22 (by omega) (by rw [dw_len_2_22]; omega)
  else
  if hc23 : j.val < 425 then
    exact checkF6List_sound_off f6_ok_2_23 (by omega) (by rw [dw_len_2_23]; omega)
  else
  if hc24 : j.val < 429 then
    exact checkF6List_sound_off f6_ok_2_24 (by omega) (by rw [dw_len_2_24]; omega)
  else
  if hc25 : j.val < 433 then
    exact checkF6List_sound_off f6_ok_2_25 (by omega) (by rw [dw_len_2_25]; omega)
  else
  if hc26 : j.val < 437 then
    exact checkF6List_sound_off f6_ok_2_26 (by omega) (by rw [dw_len_2_26]; omega)
  else
  if hc27 : j.val < 441 then
    exact checkF6List_sound_off f6_ok_2_27 (by omega) (by rw [dw_len_2_27]; omega)
  else
  if hc28 : j.val < 445 then
    exact checkF6List_sound_off f6_ok_2_28 (by omega) (by rw [dw_len_2_28]; omega)
  else
  if hc29 : j.val < 449 then
    exact checkF6List_sound_off f6_ok_2_29 (by omega) (by rw [dw_len_2_29]; omega)
  else
  if hc30 : j.val < 453 then
    exact checkF6List_sound_off f6_ok_2_30 (by omega) (by rw [dw_len_2_30]; omega)
  else
  if hc31 : j.val < 457 then
    exact checkF6List_sound_off f6_ok_2_31 (by omega) (by rw [dw_len_2_31]; omega)
  else
  if hc32 : j.val < 461 then
    exact checkF6List_sound_off f6_ok_2_32 (by omega) (by rw [dw_len_2_32]; omega)
  else
  if hc33 : j.val < 465 then
    exact checkF6List_sound_off f6_ok_2_33 (by omega) (by rw [dw_len_2_33]; omega)
  else
  if hc34 : j.val < 469 then
    exact checkF6List_sound_off f6_ok_2_34 (by omega) (by rw [dw_len_2_34]; omega)
  else
  if hc35 : j.val < 473 then
    exact checkF6List_sound_off f6_ok_2_35 (by omega) (by rw [dw_len_2_35]; omega)
  else
  if hc36 : j.val < 477 then
    exact checkF6List_sound_off f6_ok_2_36 (by omega) (by rw [dw_len_2_36]; omega)
  else
  if hc37 : j.val < 481 then
    exact checkF6List_sound_off f6_ok_2_37 (by omega) (by rw [dw_len_2_37]; omega)
  else
  if hc38 : j.val < 485 then
    exact checkF6List_sound_off f6_ok_2_38 (by omega) (by rw [dw_len_2_38]; omega)
  else
  if hc39 : j.val < 489 then
    exact checkF6List_sound_off f6_ok_2_39 (by omega) (by rw [dw_len_2_39]; omega)
  else
  exact checkF6List_sound_off f6_ok_2_40 (by omega) (by rw [dw_len_2_40]; omega)
end HknPort.CH96a.CertData


namespace HknPort.CH96a.CertData


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_0 : List DelWit6 := [⟨9806425,11640909,9798201,11604023,11338248,9244679⟩, ⟨9806426,11640922,11636792,11604024,11338248,9244680⟩, ⟨9806428,11640923,11636793,11604025,11338248,9244680⟩, ⟨9247241,11339785,11568649,11568137,11338249,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_0 : dw_3_0.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_0 : checkF6List 493 dw_3_0 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_1 : List DelWit6 := [⟨9261612,11354147,11568650,11568138,11338249,9244681⟩, ⟨9347640,11354148,11579428,11568138,11338250,9244681⟩, ⟨7509046,11354157,11579429,9704458,11338250,9244681⟩, ⟨9347636,11354158,11579438,9704458,7610890,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_1 : dw_3_1.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_1 : checkF6List 497 dw_3_1 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_2 : List DelWit6 := [⟨9347641,7734327,11636789,11568138,11338250,9244682⟩, ⟨9089614,11339787,11568649,11575331,11338251,9244681⟩, ⟨9089619,11354150,11568650,11575332,11338251,9244681⟩, ⟨9089617,11354159,9704970,11575333,11338251,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_2 : dw_3_2.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_2 : checkF6List 501 dw_3_2 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_3 : List DelWit6 := [⟨9806429,11339788,11579427,11575331,11338252,9244681⟩, ⟨9806431,11354151,11579428,11575332,11338252,9244681⟩, ⟨9806430,11354160,11579429,11575333,11338252,9244681⟩, ⟨9347677,11339789,11579436,11575331,11338253,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_3 : dw_3_3.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_3 : checkF6List 505 dw_3_3 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_4 : List DelWit6 := [⟨9347683,11354152,11579437,11575332,11338253,9244681⟩, ⟨9347680,11354161,11579438,11575333,11338253,9244681⟩, ⟨9032273,11411519,9712163,11575331,11338251,9244682⟩, ⟨9089624,11411522,9712165,11575332,11338251,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_4 : dw_3_4.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_4 : checkF6List 509 dw_3_4 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_5 : List DelWit6 := [⟨9089622,11411524,9712164,11575333,11338251,9244682⟩, ⟨9806432,11411520,11636788,11575331,11338252,9244682⟩, ⟨9806434,11411523,11636789,11575332,11338252,9244682⟩, ⟨9806433,11411525,9798197,11575333,11338252,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_5 : dw_3_5.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_5 : checkF6List 513 dw_3_5 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_6 : List DelWit6 := [⟨9347678,11411521,11636790,11575331,11338253,9244682⟩, ⟨9347681,11411526,11636791,11575333,11338253,9244682⟩, ⟨9032275,11354164,9712172,11575331,11338251,7381002⟩, ⟨9089626,11411514,9712174,11575332,11338251,7381002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_6 : dw_3_6.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_6 : checkF6List 517 dw_3_6 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_7 : List DelWit6 := [⟨9032280,11411517,9712173,11575333,11338251,7381002⟩, ⟨9806435,11354165,9798198,11575331,11338252,7381002⟩, ⟨9806436,11411515,9798199,11575332,11338252,7381002⟩, ⟨9347679,7669813,11636792,11575331,11338253,7381002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_7 : dw_3_7.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_7 : checkF6List 521 dw_3_7 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_8 : List DelWit6 := [⟨9347684,11411516,11636793,11575332,11338253,7381002⟩, ⟨9347682,11411518,9798201,11575333,11338253,7381002⟩, ⟨5290540,11339790,11568649,11575340,11338254,9244681⟩, ⟨9032265,11354153,11568650,11575341,11338254,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_8 : dw_3_8.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_8 : checkF6List 525 dw_3_8 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_9 : List DelWit6 := [⟨9032255,11354162,9704970,11575342,11338254,9244681⟩, ⟨9261661,11339791,11579436,11575340,11338255,9244681⟩, ⟨9261677,11354154,11579437,11575341,11338255,9244681⟩, ⟨9261669,11354163,11579438,11575342,11338255,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_9 : dw_3_9.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_9 : checkF6List 529 dw_3_9 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_10 : List DelWit6 := [⟨5347894,11411529,9712163,11575340,11338254,9244682⟩, ⟨9032267,11411531,9712165,11575341,11338254,9244682⟩, ⟨9032258,11411532,9712164,11575342,11338254,9244682⟩, ⟨9261662,11411530,11636790,11575340,11338255,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_10 : dw_3_10.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_10 : checkF6List 533 dw_3_10 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_11 : List DelWit6 := [⟨9261670,11411533,11636791,11575342,11338255,9244682⟩, ⟨9032248,11354166,9712172,11575340,11338254,7381002⟩, ⟨9032268,11354173,9712174,11575341,11338254,7381002⟩, ⟨9032260,11411527,9712173,11575342,11338254,7381002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_11 : dw_3_11.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_11 : checkF6List 537 dw_3_11 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_12 : List DelWit6 := [⟨9261663,11354167,11636792,11575340,11338255,7381002⟩, ⟨9261678,11354174,11636793,11575341,11338255,7381002⟩, ⟨9261671,11411528,9798201,11575342,11338255,7381002⟩, ⟨9089615,11153487,11568649,11604020,11338251,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_12 : dw_3_12.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_12 : checkF6List 541 dw_3_12 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_13 : List DelWit6 := [⟨9089620,11153490,11568650,11604021,11338251,9244683⟩, ⟨9806437,11124818,11579427,11604020,11338252,9244683⟩, ⟨9806439,11153495,11579428,11604021,11338252,9244683⟩, ⟨9806438,11153497,11579429,9765429,11338252,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_13 : dw_3_13.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_13 : checkF6List 545 dw_3_13 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_14 : List DelWit6 := [⟨9347685,11124820,11579436,11604020,11338253,9244683⟩, ⟨9347691,11124825,11579437,11604021,11338253,9244683⟩, ⟨9347688,11153499,11579438,9765429,11338253,9244683⟩, ⟨9806440,11640936,11636788,11604020,11338252,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_14 : dw_3_14.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_14 : checkF6List 549 dw_3_14 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_15 : List DelWit6 := [⟨9806442,11640937,11636789,11604021,11338252,9244684⟩, ⟨9347686,11640939,11636790,11604020,11338253,9244684⟩, ⟨9347689,11640940,11636791,9765429,11338253,9244684⟩, ⟨9347687,11411559,11636792,11604020,11338253,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_15 : dw_3_15.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_15 : checkF6List 553 dw_3_15 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_16 : List DelWit6 := [⟨9347692,11411562,11636793,11604021,11338253,9244685⟩, ⟨5290542,11153488,11568649,11604022,11338254,9244683⟩, ⟨9032256,11153493,9704970,11604023,11338254,9244683⟩, ⟨9261664,11124821,11579436,11604022,11338255,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_16 : dw_3_16.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_16 : checkF6List 557 dw_3_16 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_17 : List DelWit6 := [⟨9261672,11153500,11579438,11604023,11338255,9244683⟩, ⟨5347895,11640941,9712163,11604022,11338254,9244684⟩, ⟨9032259,11640942,9712164,11604023,11338254,9244684⟩, ⟨9261665,11640943,11636790,11604022,11338255,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_17 : dw_3_17.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_17 : checkF6List 561 dw_3_17 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_18 : List DelWit6 := [⟨9261673,11640944,11636791,11604023,11338255,9244684⟩, ⟨9032249,11411565,9712172,11604022,11338254,9244685⟩, ⟨9032261,11411567,9712173,11604023,11338254,9244685⟩, ⟨9261666,11411566,11636792,11604022,11338255,9244685⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_18 : dw_3_18.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_18 : checkF6List 565 dw_3_18 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_19 : List DelWit6 := [⟨9261674,11411568,9798201,11604023,11338255,9244685⟩, ⟨5290541,5519405,11568649,11604024,11338254,9244686⟩, ⟨9032266,11124801,11568650,11604025,11338254,9244686⟩, ⟨9261667,5605433,11579436,11604024,11338255,9244686⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_19 : dw_3_19.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_19 : checkF6List 569 dw_3_19 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_20 : List DelWit6 := [⟨9261679,11124806,11579437,11604025,11338255,9244686⟩, ⟨9261675,11124813,11579438,9765433,11338255,9244686⟩, ⟨9261668,11354212,11636792,11604024,11338255,9244687⟩, ⟨9261680,11354220,11636793,11604025,11338255,9244687⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_20 : dw_3_20.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_20 : checkF6List 573 dw_3_20 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_21 : List DelWit6 := [⟨11641510,11640890,11636794,11604026,11341856,9244678⟩, ⟨11641511,11640891,11636795,11604027,11341856,9244678⟩, ⟨9806503,11640892,11636796,11604028,11341856,9244678⟩, ⟨11641512,11640893,11636797,11604026,11341857,9244678⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_21 : dw_3_21.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_21 : checkF6List 577 dw_3_21 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_22 : List DelWit6 := [⟨11641513,11640894,11636798,11604028,11341857,9244678⟩, ⟨9770615,11640895,11636799,11604026,11044358,9244679⟩, ⟨9770617,11640896,11636800,11604027,11044358,9244679⟩, ⟨9770616,11640897,11636801,11604028,11044358,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_22 : dw_3_22.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_22 : checkF6List 581 dw_3_22 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_23 : List DelWit6 := [⟨9806504,11640898,11636802,11604026,11341856,9244679⟩, ⟨9806505,11640899,11636803,11604027,11341856,9244679⟩, ⟨11641514,11640900,11636804,11604026,11341857,9244679⟩, ⟨11641515,11640901,11636805,11604027,11341857,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_23 : dw_3_23.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_23 : checkF6List 585 dw_3_23 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_24 : List DelWit6 := [⟨9806507,11640902,11636806,11604028,11341857,9244679⟩, ⟨11641516,11640903,11636797,11604029,11341858,9244678⟩, ⟨11641517,11640904,11636798,11604030,11341858,9244678⟩, ⟨9770622,11640905,11636799,11604029,11044359,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_24 : dw_3_24.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_24 : checkF6List 589 dw_3_24 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_25 : List DelWit6 := [⟨9770623,11640906,11636801,11604030,11044359,9244679⟩, ⟨11641518,11640907,11636802,11604029,11112481,9244679⟩, ⟨11641519,11640908,11636804,11604029,11341858,9244679⟩, ⟨11641520,11640909,11636806,11604030,11341858,9244679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_25 : dw_3_25.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_25 : checkF6List 593 dw_3_25 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_26 : List DelWit6 := [⟨9745522,11640910,11636799,11604031,10761218,9244680⟩, ⟨9745524,11640911,11636800,11604032,10761218,9244680⟩, ⟨9745523,11640912,11636801,11604033,10761218,9244680⟩, ⟨9802874,11640913,11636802,11604031,11305990,9244680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_26 : dw_3_26.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_26 : checkF6List 597 dw_3_26 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_27 : List DelWit6 := [⟨9802875,11640914,11636803,11604032,11305990,9244680⟩, ⟨9802880,11640915,11636804,11604031,11305991,9244680⟩, ⟨9802882,11640916,11636805,11604032,11305991,9244680⟩, ⟨9802881,11640917,11636806,11604033,11305991,9244680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_27 : dw_3_27.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_27 : checkF6List 601 dw_3_27 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_28 : List DelWit6 := [⟨9806508,11640918,11636802,11604034,11341856,9244680⟩, ⟨9806509,11640919,11636803,11604035,11341856,9244680⟩, ⟨9806511,11640920,11636804,11604034,11341857,9244680⟩, ⟨9806512,11640921,11636805,11604035,11341857,9244680⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_28 : dw_3_28.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_28 : checkF6List 605 dw_3_28 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_29 : List DelWit6 := [⟨11641521,11640922,11636804,11604036,11341858,9244680⟩, ⟨11641522,11640923,11636805,11604037,11341858,9244680⟩, ⟨9806514,11640924,11636806,11604038,11341858,9244680⟩, ⟨4638346,11339787,11568651,11575334,11341862,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_29 : dw_3_29.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_29 : checkF6List 609 dw_3_29 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_30 : List DelWit6 := [⟨5641876,11354150,11568652,11575335,11341862,9244681⟩, ⟨5412504,11354159,11568653,11575336,11341862,9244681⟩, ⟨11641523,11354151,11579431,11575335,11341863,9244681⟩, ⟨11641524,11354160,11579432,11575336,11341863,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_30 : dw_3_30.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_30 : checkF6List 613 dw_3_30 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_31 : List DelWit6 := [⟨11641525,11354161,11579441,11575336,11341864,9244681⟩, ⟨11641526,11411519,11579444,11575334,11341862,9244682⟩, ⟨11641527,11411522,11579445,11575335,11341862,9244682⟩, ⟨11641528,11411524,9733685,11575336,11341862,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_31 : dw_3_31.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_31 : checkF6List 617 dw_3_31 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_32 : List DelWit6 := [⟨11641529,11411520,11636794,11575334,11341863,9244682⟩, ⟨11641530,11411523,11636795,11575335,11341863,9244682⟩, ⟨11641531,11411525,11636796,11575336,11341863,9244682⟩, ⟨11641532,11411521,11636797,11575334,11341864,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_32 : dw_3_32.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_32 : checkF6List 621 dw_3_32 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_33 : List DelWit6 := [⟨11641533,11411526,11636798,11575336,11341864,9244682⟩, ⟨2742405,11339790,11568651,11575343,11341865,9244681⟩, ⟨5641875,11354153,11568652,11575344,11341865,9244681⟩, ⟨5412501,11354162,11568653,11575345,11341865,9244681⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_33 : dw_3_33.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_33 : checkF6List 625 dw_3_33 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_34 : List DelWit6 := [⟨2971810,11339791,11579439,11575343,11341866,9244681⟩, ⟨11641534,11354154,11579440,11575344,11341866,9244681⟩, ⟨11641535,11354163,11579441,11575345,11341866,9244681⟩, ⟨11641536,11411529,11579444,11575343,11341865,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_34 : dw_3_34.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_34 : checkF6List 629 dw_3_34 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_35 : List DelWit6 := [⟨11641537,11411531,11579445,11575344,11341865,9244682⟩, ⟨11641538,11411532,9733685,11575345,11341865,9244682⟩, ⟨11641539,11411530,11636797,11575343,11341866,9244682⟩, ⟨11641540,11411533,11636798,11575345,11341866,9244682⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_35 : dw_3_35.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_35 : checkF6List 633 dw_3_35 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_36 : List DelWit6 := [⟨11641541,11354166,11636799,11575343,11341865,7381002⟩, ⟨11641542,11354173,11636800,11575344,11341865,7381002⟩, ⟨11641543,11411527,11636801,11575345,11341865,7381002⟩, ⟨11641544,11354167,11636804,11575343,11341866,7381002⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_36 : dw_3_36.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_36 : checkF6List 637 dw_3_36 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_37 : List DelWit6 := [⟨11641545,11354174,11636805,11575344,11341866,7381002⟩, ⟨11641546,11411528,11636806,11575345,11341866,7381002⟩, ⟨4609674,11153486,11568651,11575348,11341859,9244683⟩, ⟨5641880,11153489,11568652,11575349,11341859,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_37 : dw_3_37.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_37 : checkF6List 641 dw_3_37 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_38 : List DelWit6 := [⟨5412500,11153491,11568653,9733173,11341859,9244683⟩, ⟨9806518,11124817,11579430,11575348,11341860,9244683⟩, ⟨9806520,11153494,11579431,11575349,11341860,9244683⟩, ⟨9806519,11153496,11579432,9733173,11341860,9244683⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_38 : dw_3_38.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_38 : checkF6List 645 dw_3_38 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_39 : List DelWit6 := [⟨9344182,11124819,11579439,11575348,11341861,9244683⟩, ⟨9344188,11124824,11579440,11575349,11341861,9244683⟩, ⟨9344185,11153498,11579441,9733173,11341861,9244683⟩, ⟨3254932,11640925,11579444,11575348,11341859,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_39 : dw_3_39.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_39 : checkF6List 649 dw_3_39 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_40 : List DelWit6 := [⟨9806516,11640926,11579445,11575349,11341859,9244684⟩, ⟨9806515,11640927,9733685,9733173,11341859,9244684⟩, ⟨9806521,11640928,11636794,11575348,11341860,9244684⟩, ⟨9806523,11640929,11636795,11575349,11341860,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_40 : dw_3_40.length = 4 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_40 : checkF6List 653 dw_3_40 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def dw_3_41 : List DelWit6 := [⟨9806522,11640930,11636796,9733173,11341860,9244684⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem dw_len_3_41 : dw_3_41.length = 1 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem f6_ok_3_41 : checkF6List 657 dw_3_41 = true := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem f6Eval_shard_3 (j : Fin 6583) (hlo : 493 ≤ j.val) (hhi : j.val < 658) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 497 then
    exact checkF6List_sound_off f6_ok_3_0 (by omega) (by rw [dw_len_3_0]; omega)
  else
  if hc1 : j.val < 501 then
    exact checkF6List_sound_off f6_ok_3_1 (by omega) (by rw [dw_len_3_1]; omega)
  else
  if hc2 : j.val < 505 then
    exact checkF6List_sound_off f6_ok_3_2 (by omega) (by rw [dw_len_3_2]; omega)
  else
  if hc3 : j.val < 509 then
    exact checkF6List_sound_off f6_ok_3_3 (by omega) (by rw [dw_len_3_3]; omega)
  else
  if hc4 : j.val < 513 then
    exact checkF6List_sound_off f6_ok_3_4 (by omega) (by rw [dw_len_3_4]; omega)
  else
  if hc5 : j.val < 517 then
    exact checkF6List_sound_off f6_ok_3_5 (by omega) (by rw [dw_len_3_5]; omega)
  else
  if hc6 : j.val < 521 then
    exact checkF6List_sound_off f6_ok_3_6 (by omega) (by rw [dw_len_3_6]; omega)
  else
  if hc7 : j.val < 525 then
    exact checkF6List_sound_off f6_ok_3_7 (by omega) (by rw [dw_len_3_7]; omega)
  else
  if hc8 : j.val < 529 then
    exact checkF6List_sound_off f6_ok_3_8 (by omega) (by rw [dw_len_3_8]; omega)
  else
  if hc9 : j.val < 533 then
    exact checkF6List_sound_off f6_ok_3_9 (by omega) (by rw [dw_len_3_9]; omega)
  else
  if hc10 : j.val < 537 then
    exact checkF6List_sound_off f6_ok_3_10 (by omega) (by rw [dw_len_3_10]; omega)
  else
  if hc11 : j.val < 541 then
    exact checkF6List_sound_off f6_ok_3_11 (by omega) (by rw [dw_len_3_11]; omega)
  else
  if hc12 : j.val < 545 then
    exact checkF6List_sound_off f6_ok_3_12 (by omega) (by rw [dw_len_3_12]; omega)
  else
  if hc13 : j.val < 549 then
    exact checkF6List_sound_off f6_ok_3_13 (by omega) (by rw [dw_len_3_13]; omega)
  else
  if hc14 : j.val < 553 then
    exact checkF6List_sound_off f6_ok_3_14 (by omega) (by rw [dw_len_3_14]; omega)
  else
  if hc15 : j.val < 557 then
    exact checkF6List_sound_off f6_ok_3_15 (by omega) (by rw [dw_len_3_15]; omega)
  else
  if hc16 : j.val < 561 then
    exact checkF6List_sound_off f6_ok_3_16 (by omega) (by rw [dw_len_3_16]; omega)
  else
  if hc17 : j.val < 565 then
    exact checkF6List_sound_off f6_ok_3_17 (by omega) (by rw [dw_len_3_17]; omega)
  else
  if hc18 : j.val < 569 then
    exact checkF6List_sound_off f6_ok_3_18 (by omega) (by rw [dw_len_3_18]; omega)
  else
  if hc19 : j.val < 573 then
    exact checkF6List_sound_off f6_ok_3_19 (by omega) (by rw [dw_len_3_19]; omega)
  else
  if hc20 : j.val < 577 then
    exact checkF6List_sound_off f6_ok_3_20 (by omega) (by rw [dw_len_3_20]; omega)
  else
  if hc21 : j.val < 581 then
    exact checkF6List_sound_off f6_ok_3_21 (by omega) (by rw [dw_len_3_21]; omega)
  else
  if hc22 : j.val < 585 then
    exact checkF6List_sound_off f6_ok_3_22 (by omega) (by rw [dw_len_3_22]; omega)
  else
  if hc23 : j.val < 589 then
    exact checkF6List_sound_off f6_ok_3_23 (by omega) (by rw [dw_len_3_23]; omega)
  else
  if hc24 : j.val < 593 then
    exact checkF6List_sound_off f6_ok_3_24 (by omega) (by rw [dw_len_3_24]; omega)
  else
  if hc25 : j.val < 597 then
    exact checkF6List_sound_off f6_ok_3_25 (by omega) (by rw [dw_len_3_25]; omega)
  else
  if hc26 : j.val < 601 then
    exact checkF6List_sound_off f6_ok_3_26 (by omega) (by rw [dw_len_3_26]; omega)
  else
  if hc27 : j.val < 605 then
    exact checkF6List_sound_off f6_ok_3_27 (by omega) (by rw [dw_len_3_27]; omega)
  else
  if hc28 : j.val < 609 then
    exact checkF6List_sound_off f6_ok_3_28 (by omega) (by rw [dw_len_3_28]; omega)
  else
  if hc29 : j.val < 613 then
    exact checkF6List_sound_off f6_ok_3_29 (by omega) (by rw [dw_len_3_29]; omega)
  else
  if hc30 : j.val < 617 then
    exact checkF6List_sound_off f6_ok_3_30 (by omega) (by rw [dw_len_3_30]; omega)
  else
  if hc31 : j.val < 621 then
    exact checkF6List_sound_off f6_ok_3_31 (by omega) (by rw [dw_len_3_31]; omega)
  else
  if hc32 : j.val < 625 then
    exact checkF6List_sound_off f6_ok_3_32 (by omega) (by rw [dw_len_3_32]; omega)
  else
  if hc33 : j.val < 629 then
    exact checkF6List_sound_off f6_ok_3_33 (by omega) (by rw [dw_len_3_33]; omega)
  else
  if hc34 : j.val < 633 then
    exact checkF6List_sound_off f6_ok_3_34 (by omega) (by rw [dw_len_3_34]; omega)
  else
  if hc35 : j.val < 637 then
    exact checkF6List_sound_off f6_ok_3_35 (by omega) (by rw [dw_len_3_35]; omega)
  else
  if hc36 : j.val < 641 then
    exact checkF6List_sound_off f6_ok_3_36 (by omega) (by rw [dw_len_3_36]; omega)
  else
  if hc37 : j.val < 645 then
    exact checkF6List_sound_off f6_ok_3_37 (by omega) (by rw [dw_len_3_37]; omega)
  else
  if hc38 : j.val < 649 then
    exact checkF6List_sound_off f6_ok_3_38 (by omega) (by rw [dw_len_3_38]; omega)
  else
  if hc39 : j.val < 653 then
    exact checkF6List_sound_off f6_ok_3_39 (by omega) (by rw [dw_len_3_39]; omega)
  else
  if hc40 : j.val < 657 then
    exact checkF6List_sound_off f6_ok_3_40 (by omega) (by rw [dw_len_3_40]; omega)
  else
  exact checkF6List_sound_off f6_ok_3_41 (by omega) (by rw [dw_len_3_41]; omega)
end HknPort.CH96a.CertData
