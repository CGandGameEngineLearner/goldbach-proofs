import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.GraphCore
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.SmallTablesPart2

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

def T4SinkY6Tree_31_s7 : R8Tree (Nat) := (.node (.node (.leaf 1811285) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 1115393) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 6909470) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 225210) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 38045) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 5877) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)))
def T4SinkY6Tree_31 : R8Tree (Nat) := .node T4SinkY6Tree_31_s0 T4SinkY6Tree_31_s1 T4SinkY6Tree_31_s2 T4SinkY6Tree_31_s3 T4SinkY6Tree_31_s4 T4SinkY6Tree_31_s5 T4SinkY6Tree_31_s6 T4SinkY6Tree_31_s7
def g3Cone_31 : Nat × Nat × Nat := (193, 594149, 21174)

def checkAMGMList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (p, w, mu) :: rest => Nat.ble (mu * mu) (4 * p * w) && checkAMGMList rest

def conesChunk_0 : List (Nat × Nat × Nat) := [(492,300417,20261), (482,980329,40915), (7966,2990988,211554), (43703,6218915,699525), (5321,10746975,402349), (3566,5393992,247977), (7875,17526771,675169), (4285,6290406,299660), (43703,6218915,699525), (5321,10746975,402349), (3566,5393992,247977), (1936,3492985,146811), (337,273749,16437), (900,1842903,77178), (42791,5908468,652043), (1736,3006057,132234), (7875,17526771,675169), (4285,6290406,299660), (42791,5908468,652043), (1736,3006057,132234), (446,860750,36694), (527,308959,21179), (26,21466,1349), (142,431844,15485), (3348,5061779,230812), (11186,20532838,874826), (119,356950,12830), (1729,2994687,131668), (52681,116764320,4886554), (929,1972694,81293), (2587,3925776,171160), (828,1398331,54860), (17180,43782087,1726153), (476,1041770,39819), (21,20458,1232), (169,521418,18577), (1064,1852643,75753), (169,518060,18516), (144,434945,15617), (1293,2021885,90426)]
theorem conesChunk_ok_0 : checkAMGMList conesChunk_0 = true := rfl
def conesChunk_40 : List (Nat × Nat × Nat) := [(134,400120,14453), (21,20009,1204), (248,18384,3229), (24,3071,505), (125,32506,3206), (60,8249,1138), (133,36794,3532), (3,3860,186), (53,7029,1021), (58,15057,1512), (61,8514,1173), (2520,121450,23341), (18,2078,382), (40,4628,749), (3,3833,179), (420,52537,6462), (535,126833,12577), (7504,821946,106971), (248,20877,3397), (429,67788,6908), (3,3952,189), (2,4395,154), (53,6844,1016), (62,8677,1192), (61,16078,1612), (40,4731,759), (18,2117,388), (3170,166767,31448), (3,3827,180), (3,3974,191), (9572,1009444,149716), (711,143887,15964), (2,4399,154), (625,91340,10831), (444,97419,8243), (254,21509,3514), (130,30544,3180), (3,3883,188), (7134,459593,75670), (257,22604,3656)]
theorem conesChunk_ok_40 : checkAMGMList conesChunk_40 = true := rfl
def conesChunk_80 : List (Nat × Nat × Nat) := [(492,69281,8158), (552,66878,8732), (2,4402,154), (718,129039,14609), (284,20718,3678), (32,4848,692), (6150,195113,39573), (97,9650,1509), (40,4524,744), (2,4381,154), (65,9482,1287), (3,3882,189), (3,3965,190), (2,4403,154), (562,86248,10078), (259,22633,3669), (400,65842,6839), (269,23094,3838), (7428,499172,80951), (101,9906,1578), (18,2122,389), (64,18216,1750), (3,3961,190), (2,4385,154), (1,5658,140), (6689,628532,79913), (100,10054,1561), (127,37405,3486), (3,3872,189), (513,109550,11286), (649,144114,15112), (2,4384,154), (6007,1881153,121848), (517,96927,9051), (271,23035,3848), (41,4730,764), (2,4385,154), (7292,1461690,135456), (105,10351,1652), (286,21486,3769)]
theorem conesChunk_ok_80 : checkAMGMList conesChunk_80 = true := rfl
def conesChunk_120 : List (Nat × Nat × Nat) := [(34,5114,726), (9845,370783,84074), (261,21176,3577), (139,34666,3511), (104,9888,1612), (73,10650,1447), (2,4244,160), (40,4516,744), (655,76275,10369), (73,10662,1446), (2,4392,154), (102,10180,1621), (2,4386,154), (2,4235,160), (40,4706,761), (2,4394,154), (572,147150,13683), (2,4369,155), (105,10380,1655), (70,11126,1444), (2,4234,160), (9095,487385,97520), (265,23975,3854), (72,10993,1470), (103,10704,1664), (141,42519,3916), (2,4227,160), (169,25318,3235), (10,5423,452), (207,124807,8052), (20777,3305729,339510), (1189,789495,33976), (202,33570,4041), (13,13505,838), (3005,7366393,253468), (7599,4467749,211583), (944,1436414,57935), (120,237605,9437), (1421,1853489,60184), (346,626622,27033)]
theorem conesChunk_ok_120 : checkAMGMList conesChunk_120 = true := rfl
def conesChunk_160 : List (Nat × Nat × Nat) := [(40,119280,4351), (199,32532,3920), (2454,2587883,135359), (13,13204,817), (11,6318,509), (787,71322,11173), (7,3905,311), (1123,2989703,59763), (121,257849,9902), (15641,1880032,155149), (1171,1741219,75173), (219,125298,8349), (376,516600,21927), (233455109,896109864622,28927594057), (17552,4785192,312886), (19,49559,1935), (11,12448,714), (313,32944,4875), (247,150714,10228), (1268,1042370,49347), (22164,6060632,495026), (13,10173,702), (2358,9763490,248347), (12560,45637821,1456701), (11,6278,509), (7,3898,309), (796,71008,11230), (17110,4803241,311559), (15332,3842825,210953), (816,1386806,58667), (1342,2355095,96177), (470,816401,32636), (222,499276,18751), (1385,919163,40858), (139,117763,6654), (2886,7463216,256322), (181,340558,14507), (19943,4542417,369126), (45,132858,4830), (43,129106,4693)]
theorem conesChunk_ok_160 : checkAMGMList conesChunk_160 = true := rfl
def conesChunk_200 : List (Nat × Nat × Nat) := [(2841,1386692,107085), (11,12333,708), (324,33460,4999), (334,706580,28069), (37,111253,4033), (1974,1286296,73267), (300,31837,4612), (11,12379,710), (232,38776,4692), (8,4771,371), (175,344985,14362), (2224,6335569,191513), (43,131368,4740), (39,115375,4206), (10,12105,694), (312,32728,4785), (1492,988401,53241), (162,130158,7861), (483,688772,30599), (10,10202,635), (7,3899,311), (8,5255,397), (7527,2294759,174088), (1552,2685376,113304), (1845,3311340,140371), (339,688340,28478), (739,1325677,56383), (2178,3218345,153143), (500,656035,30751), (264,154865,10671), (1954,4821060,185692), (51,154886,5566), (658,1062379,46916), (10,10006,624), (223,40996,4722), (8,4716,367), (8454,3695160,250019), (3761,5689201,263224), (1223,2694290,110428), (1940,3359839,149264)]
theorem conesChunk_ok_200 : checkAMGMList conesChunk_200 = true := rfl
def conesChunk_240 : List (Nat × Nat × Nat) := [(212520675,541787833087,21460757277), (193,594149,21174)]
theorem conesChunk_ok_240 : checkAMGMList conesChunk_240 = true := rfl
end HknPort.CH96a.CertData
