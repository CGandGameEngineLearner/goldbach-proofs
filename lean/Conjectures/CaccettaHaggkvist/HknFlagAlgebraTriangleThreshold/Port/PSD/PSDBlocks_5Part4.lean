import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.PSD.PSDCore
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.PSD.KPowers
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.PSD.PSDBlocks_5Part3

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

namespace HknPort.CH96a.PSD


open scoped BigOperators

set_option maxRecDepth 8192 in
def Q_t4_11_t0_s61 : R8Tree SVal := (.node (.node (.leaf ⟨527333546,0⟩) (.leaf ⟨94477768,0⟩) (.leaf ⟨46285390,0⟩) (.leaf ⟨0,75577779⟩) (.leaf ⟨72558277,0⟩) (.leaf ⟨0,112257509093⟩) (.leaf ⟨0,9645869278⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,20814190⟩) (.leaf ⟨181235249,0⟩) (.leaf ⟨0,551017399⟩) (.leaf ⟨289994441,0⟩) (.leaf ⟨0,919835520⟩) (.leaf ⟨0,1153857992⟩) (.leaf ⟨0,707384076⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,477753579⟩) (.leaf ⟨0,1610319157⟩) (.leaf ⟨1972039958,0⟩) (.leaf ⟨0,142021788⟩) (.leaf ⟨0,410434959⟩) (.leaf ⟨0,67892200⟩) (.leaf ⟨482212664,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,16401541373⟩) (.leaf ⟨0,1046707568⟩) (.leaf ⟨2567341356,0⟩) (.leaf ⟨143341914,0⟩) (.leaf ⟨6989511244,0⟩) (.leaf ⟨839167738,0⟩) (.leaf ⟨0,5558559⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,156662310⟩) (.leaf ⟨1086157278,0⟩) (.leaf ⟨0,189398172⟩) (.leaf ⟨0,848999632⟩) (.leaf ⟨43374862,0⟩) (.leaf ⟨0,927080444⟩) (.leaf ⟨0,500907995⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨261339632,0⟩) (.leaf ⟨0,472843664⟩) (.leaf ⟨29832684,0⟩) (.leaf ⟨0,1246855448⟩) (.leaf ⟨1609127454,0⟩) (.leaf ⟨0,140540972⟩) (.leaf ⟨0,174718878⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨11453923,0⟩) (.leaf ⟨0,929531835⟩) (.leaf ⟨0,263849231⟩) (.leaf ⟨212631477,0⟩) (.leaf ⟨0,3049428272⟩) (.leaf ⟨66633474,0⟩) (.leaf ⟨15348874,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,156968349⟩) (.leaf ⟨0,1158117099⟩) (.leaf ⟨10379767,0⟩) (.leaf ⟨28521456,0⟩) (.leaf ⟨55071624,0⟩) (.leaf ⟨0,85803728⟩) (.leaf ⟨7294169447,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def Q_t4_11_t0_s62 : R8Tree SVal := (.node (.node (.leaf ⟨0,153870891⟩) (.leaf ⟨93583447,0⟩) (.leaf ⟨0,76424588⟩) (.leaf ⟨1275297893,0⟩) (.leaf ⟨158566837,0⟩) (.leaf ⟨2307615424,0⟩) (.leaf ⟨0,1830963908⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨34407692,0⟩) (.leaf ⟨0,3058513887⟩) (.leaf ⟨0,1204062158⟩) (.leaf ⟨0,5969128⟩) (.leaf ⟨0,174831502⟩) (.leaf ⟨0,6236796484⟩) (.leaf ⟨209578006,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,1043747523⟩) (.leaf ⟨33105376,0⟩) (.leaf ⟨374618188,0⟩) (.leaf ⟨0,767764755⟩) (.leaf ⟨121544509,0⟩) (.leaf ⟨237939092,0⟩) (.leaf ⟨0,35253692⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,3114892177⟩) (.leaf ⟨0,5656504918⟩) (.leaf ⟨0,758800916⟩) (.leaf ⟨0,502400886⟩) (.leaf ⟨0,511022915⟩) (.leaf ⟨0,567740230⟩) (.leaf ⟨46146263,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨46285390,0⟩) (.leaf ⟨0,3806732781⟩) (.leaf ⟨13845890,0⟩) (.leaf ⟨574030816,0⟩) (.leaf ⟨0,358883294⟩) (.leaf ⟨93097368,0⟩) (.leaf ⟨0,1295769136⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,19102333⟩) (.leaf ⟨319251782,0⟩) (.leaf ⟨0,246485600⟩) (.leaf ⟨125306344,0⟩) (.leaf ⟨4165264576,0⟩) (.leaf ⟨41021598,0⟩) (.leaf ⟨0,172199351⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,94701783⟩) (.leaf ⟨93497345,0⟩) (.leaf ⟨0,683200112⟩) (.leaf ⟨0,62137513⟩) (.leaf ⟨0,3019257825⟩) (.leaf ⟨0,110095822⟩) (.leaf ⟨0,259027870⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,406256624⟩) (.leaf ⟨337990803,0⟩) (.leaf ⟨10315843,0⟩) (.leaf ⟨0,47163619⟩) (.leaf ⟨0,929096696⟩) (.leaf ⟨0,187414877⟩) (.leaf ⟨0,149975896⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def Q_t4_11_t0_s63 : R8Tree SVal := (.node (.node (.leaf ⟨0,1076403717⟩) (.leaf ⟨72558277,0⟩) (.leaf ⟨152119009,0⟩) (.leaf ⟨0,358883294⟩) (.leaf ⟨34867783,0⟩) (.leaf ⟨116535654010,0⟩) (.leaf ⟨2696067625,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,68355601⟩) (.leaf ⟨860770378,0⟩) (.leaf ⟨0,264770464⟩) (.leaf ⟨0,301077703⟩) (.leaf ⟨256771215,0⟩) (.leaf ⟨0,5134958144⟩) (.leaf ⟨0,758606633⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,229527729⟩) (.leaf ⟨1671700350,0⟩) (.leaf ⟨0,550783625⟩) (.leaf ⟨0,631828515⟩) (.leaf ⟨0,440115839⟩) (.leaf ⟨0,93406420⟩) (.leaf ⟨0,251553220⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨4582064255,0⟩) (.leaf ⟨0,4660143218⟩) (.leaf ⟨2751959860,0⟩) (.leaf ⟨197070774,0⟩) (.leaf ⟨0,3645664908⟩) (.leaf ⟨0,296647873⟩) (.leaf ⟨4396742,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,167915612⟩) (.leaf ⟨1493874813,0⟩) (.leaf ⟨98812874,0⟩) (.leaf ⟨300317056,0⟩) (.leaf ⟨0,34119196⟩) (.leaf ⟨0,1095036856⟩) (.leaf ⟨1421397504,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,136390842⟩) (.leaf ⟨167500487,0⟩) (.leaf ⟨0,23411810⟩) (.leaf ⟨0,1473782088⟩) (.leaf ⟨0,4566090152⟩) (.leaf ⟨286913754,0⟩) (.leaf ⟨0,133688723⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,8999132⟩) (.leaf ⟨0,1099574365⟩) (.leaf ⟨748700480,0⟩) (.leaf ⟨0,434304864⟩) (.leaf ⟨0,2341195131⟩) (.leaf ⟨218900457,0⟩) (.leaf ⟨72899556,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨445417144,0⟩) (.leaf ⟨2364158988,0⟩) (.leaf ⟨7991188,0⟩) (.leaf ⟨93647631,0⟩) (.leaf ⟨261422672,0⟩) (.leaf ⟨0,41215745⟩) (.leaf ⟨0,7572285985⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_0 : R8Tree SVal := .node Q_t4_11_t0_s0 Q_t4_11_t0_s8 Q_t4_11_t0_s16 Q_t4_11_t0_s24 Q_t4_11_t0_s32 Q_t4_11_t0_s40 Q_t4_11_t0_s48 Q_t4_11_t0_s56
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_1 : R8Tree SVal := .node Q_t4_11_t0_s1 Q_t4_11_t0_s9 Q_t4_11_t0_s17 Q_t4_11_t0_s25 Q_t4_11_t0_s33 Q_t4_11_t0_s41 Q_t4_11_t0_s49 Q_t4_11_t0_s57
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_2 : R8Tree SVal := .node Q_t4_11_t0_s2 Q_t4_11_t0_s10 Q_t4_11_t0_s18 Q_t4_11_t0_s26 Q_t4_11_t0_s34 Q_t4_11_t0_s42 Q_t4_11_t0_s50 Q_t4_11_t0_s58
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_3 : R8Tree SVal := .node Q_t4_11_t0_s3 Q_t4_11_t0_s11 Q_t4_11_t0_s19 Q_t4_11_t0_s27 Q_t4_11_t0_s35 Q_t4_11_t0_s43 Q_t4_11_t0_s51 Q_t4_11_t0_s59
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_4 : R8Tree SVal := .node Q_t4_11_t0_s4 Q_t4_11_t0_s12 Q_t4_11_t0_s20 Q_t4_11_t0_s28 Q_t4_11_t0_s36 Q_t4_11_t0_s44 Q_t4_11_t0_s52 Q_t4_11_t0_s60
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_5 : R8Tree SVal := .node Q_t4_11_t0_s5 Q_t4_11_t0_s13 Q_t4_11_t0_s21 Q_t4_11_t0_s29 Q_t4_11_t0_s37 Q_t4_11_t0_s45 Q_t4_11_t0_s53 Q_t4_11_t0_s61
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_6 : R8Tree SVal := .node Q_t4_11_t0_s6 Q_t4_11_t0_s14 Q_t4_11_t0_s22 Q_t4_11_t0_s30 Q_t4_11_t0_s38 Q_t4_11_t0_s46 Q_t4_11_t0_s54 Q_t4_11_t0_s62
set_option maxRecDepth 8192 in
def Q_t4_11_t0_m0_7 : R8Tree SVal := .node Q_t4_11_t0_s7 Q_t4_11_t0_s15 Q_t4_11_t0_s23 Q_t4_11_t0_s31 Q_t4_11_t0_s39 Q_t4_11_t0_s47 Q_t4_11_t0_s55 Q_t4_11_t0_s63
set_option maxRecDepth 8192 in
def Q_t4_11_t0 : R8Tree SVal := .node Q_t4_11_t0_m0_0 Q_t4_11_t0_m0_1 Q_t4_11_t0_m0_2 Q_t4_11_t0_m0_3 Q_t4_11_t0_m0_4 Q_t4_11_t0_m0_5 Q_t4_11_t0_m0_6 Q_t4_11_t0_m0_7
set_option maxRecDepth 8192 in
def get_Q_t4_11 (idx : Nat) : SVal := R8Tree.get4 SVal.zero Q_t4_11_t0 idx
set_option maxRecDepth 8192 in
def V_t4_11_t0_s0 : R8Tree SVal := (.node (.node (.leaf ⟨6567,0⟩) (.leaf ⟨0,22961⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,92443⟩) (.leaf ⟨0,5186⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,6704⟩) (.leaf ⟨68725,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨94384,0⟩) (.leaf ⟨104030,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,41026⟩) (.leaf ⟨14525,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨11116,0⟩) (.leaf ⟨0,54356⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,11269⟩) (.leaf ⟨0,21393⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨12803,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0_s1 : R8Tree SVal := (.node (.node (.leaf ⟨31,0⟩) (.leaf ⟨963,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨837,0⟩) (.leaf ⟨233,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨47,0⟩) (.leaf ⟨0,16⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,1135⟩) (.leaf ⟨0,243⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨2540,0⟩) (.leaf ⟨0,97⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,231⟩) (.leaf ⟨0,729⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,165⟩) (.leaf ⟨647,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨62,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0_s2 : R8Tree SVal := (.node (.node (.leaf ⟨0,22961⟩) (.leaf ⟨0,9277⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,3106⟩) (.leaf ⟨0,8137⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,10192⟩) (.leaf ⟨328840,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨177437,0⟩) (.leaf ⟨0,11092⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨50439,0⟩) (.leaf ⟨6122,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨50900,0⟩) (.leaf ⟨0,14024⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,1123⟩) (.leaf ⟨18766,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨23414,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0_s3 : R8Tree SVal := (.node (.node (.leaf ⟨0,355⟩) (.leaf ⟨1064,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,34⟩) (.leaf ⟨356,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,69⟩) (.leaf ⟨1147,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨1514,0⟩) (.leaf ⟨0,176⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,36⟩) (.leaf ⟨0,74⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨104,0⟩) (.leaf ⟨765,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,36⟩) (.leaf ⟨0,589⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,19⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0_s4 : R8Tree SVal := (.node (.node (.leaf ⟨6701,0⟩) (.leaf ⟨0,9181⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨5134,0⟩) (.leaf ⟨137327,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,22269⟩) (.leaf ⟨0,6760⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨33691,0⟩) (.leaf ⟨0,59957⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,14909⟩) (.leaf ⟨0,21457⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,3721⟩) (.leaf ⟨9474,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨9283,0⟩) (.leaf ⟨0,1886⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨60608,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0_s5 : R8Tree SVal := (.node (.node (.leaf ⟨26,0⟩) (.leaf ⟨0,155⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨183,0⟩) (.leaf ⟨0,4164⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨91,0⟩) (.leaf ⟨184,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,472⟩) (.leaf ⟨0,2182⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨646,0⟩) (.leaf ⟨352,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨7,0⟩) (.leaf ⟨0,134⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,118⟩) (.leaf ⟨7,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨1264,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0_s6 : R8Tree SVal := (.node (.node (.leaf ⟨46872,0⟩) (.leaf ⟨0,7120⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,10201⟩) (.leaf ⟨0,38650⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,4897⟩) (.leaf ⟨0,341373⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,49580⟩) (.leaf ⟨0,49357⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨54067,0⟩) (.leaf ⟨8417,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,26556⟩) (.leaf ⟨4965,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨882,0⟩) (.leaf ⟨22182,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,66440⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0_s7 : R8Tree SVal := (.node (.node (.leaf ⟨495,0⟩) (.leaf ⟨127,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨50,0⟩) (.leaf ⟨808,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨9,0⟩) (.leaf ⟨0,359⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,1505⟩) (.leaf ⟨1438,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,485⟩) (.leaf ⟨256,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,286⟩) (.leaf ⟨0,476⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨0,37⟩) (.leaf ⟨0,139⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)) (.node (.leaf ⟨72,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩) (.leaf ⟨0,0⟩)))
set_option maxRecDepth 8192 in
def V_t4_11_t0 : R8Tree SVal := .node V_t4_11_t0_s0 V_t4_11_t0_s1 V_t4_11_t0_s2 V_t4_11_t0_s3 V_t4_11_t0_s4 V_t4_11_t0_s5 V_t4_11_t0_s6 V_t4_11_t0_s7
set_option maxRecDepth 8192 in
def get_V_t4_11 (idx : Nat) : SVal := R8Tree.get3 SVal.zero V_t4_11_t0 idx
set_option maxRecDepth 8192 in
def Qfn_t4_11 (i j : Nat) : SVal := get_Q_t4_11 (i * 60 + j)
set_option maxRecDepth 8192 in
def Vfn_t4_11 (i k : Nat) : SVal := get_V_t4_11 (i * 2 + k)
set_option maxRecDepth 8192 in
theorem qb_t4_11_0 : R8Tree.allOk (fun v => Nat.ble (v.pos + v.neg) 4398046511104) Q_t4_11_t0 = true := rfl
set_option maxRecDepth 8192 in
theorem vb_t4_11_0 : R8Tree.allOk (fun v => Nat.ble (v.pos + v.neg) 2097152) V_t4_11_t0 = true := rfl
set_option maxRecDepth 8192 in
theorem qbound_t4_11 (idx : Nat) : (get_Q_t4_11 idx).pos + (get_Q_t4_11 idx).neg ≤ 4398046511104 := by
  unfold get_Q_t4_11
  exact Nat.le_of_ble_eq_true (R8Tree.get4_ok (by decide) qb_t4_11_0 idx)
set_option maxRecDepth 8192 in
theorem vbound_t4_11 (idx : Nat) : (get_V_t4_11 idx).pos + (get_V_t4_11 idx).neg ≤ 2097152 := by
  unfold get_V_t4_11
  exact Nat.le_of_ble_eq_true (R8Tree.get3_ok (by decide) vb_t4_11_0 idx)
set_option maxRecDepth 8192 in
theorem kron_t4_11_0 : checkKronChunk BM_60 60 0 28 2 Qfn_t4_11 Vfn_t4_11 = true := rfl
set_option maxRecDepth 8192 in
theorem kron_t4_11_1 : checkKronChunk BM_60 60 28 28 2 Qfn_t4_11 Vfn_t4_11 = true := rfl
set_option maxRecDepth 8192 in
theorem kron_t4_11_2 : checkKronChunk BM_60 60 56 4 2 Qfn_t4_11 Vfn_t4_11 = true := rfl
set_option maxRecDepth 8192 in
theorem Q_eq_VVT_t4_11 (i j : Fin 60) :
    (Qfn_t4_11 i.val j.val).toInt = ∑ k : Fin 2, (Vfn_t4_11 i.val k.val).toInt * (Vfn_t4_11 j.val k.val).toInt := by
  if hc0 : j.val < 28 then
    have h := checkKronChunk_sound BM_60_eq (by omega) Qfn_t4_11 Vfn_t4_11
      (fun a b => qbound_t4_11 _) (fun a b => vbound_t4_11 _) (fun a b => vbound_t4_11 _) kron_t4_11_0 i ⟨j.val - 0, by omega⟩
    simpa [show 0 + (j.val - 0) = j.val by omega] using h
  else
  if hc1 : j.val < 56 then
    have h := checkKronChunk_sound BM_60_eq (by omega) Qfn_t4_11 Vfn_t4_11
      (fun a b => qbound_t4_11 _) (fun a b => vbound_t4_11 _) (fun a b => vbound_t4_11 _) kron_t4_11_1 i ⟨j.val - 28, by omega⟩
    simpa [show 28 + (j.val - 28) = j.val by omega] using h
  else
  have h := checkKronChunk_sound BM_60_eq (by omega) Qfn_t4_11 Vfn_t4_11
    (fun a b => qbound_t4_11 _) (fun a b => vbound_t4_11 _) (fun a b => vbound_t4_11 _) kron_t4_11_2 i ⟨j.val - 56, by omega⟩
  simpa [show 56 + (j.val - 56) = j.val by omega] using h

end HknPort.CH96a.PSD
