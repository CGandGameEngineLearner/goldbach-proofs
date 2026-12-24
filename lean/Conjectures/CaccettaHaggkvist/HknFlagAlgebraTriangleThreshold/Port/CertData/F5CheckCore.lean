import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.BasisData
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.SmallTablesCheck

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


set_option maxRecDepth 16384 in
def getF5G (h5 : Nat) : G6 := R8Tree.get3 ⟨0,0,0,0,0,0⟩ BasisData.F5Tree h5


set_option maxRecDepth 16384 in
def perms5_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0,1,2,3,4), (0,1,2,4,3), (0,1,3,2,4), (0,1,3,4,2), (0,1,4,2,3), (0,1,4,3,2), (0,2,1,3,4), (0,2,1,4,3), (0,2,3,1,4), (0,2,3,4,1), (0,2,4,1,3), (0,2,4,3,1), (0,3,1,2,4), (0,3,1,4,2), (0,3,2,1,4), (0,3,2,4,1), (0,3,4,1,2), (0,3,4,2,1), (0,4,1,2,3), (0,4,1,3,2), (0,4,2,1,3), (0,4,2,3,1), (0,4,3,1,2), (0,4,3,2,1), (1,0,2,3,4), (1,0,2,4,3), (1,0,3,2,4), (1,0,3,4,2), (1,0,4,2,3), (1,0,4,3,2), (1,2,0,3,4), (1,2,0,4,3), (1,2,3,0,4), (1,2,3,4,0), (1,2,4,0,3), (1,2,4,3,0), (1,3,0,2,4), (1,3,0,4,2), (1,3,2,0,4), (1,3,2,4,0)]
set_option maxRecDepth 16384 in
def perms5_40 : List (Nat × Nat × Nat × Nat × Nat) := [(1,3,4,0,2), (1,3,4,2,0), (1,4,0,2,3), (1,4,0,3,2), (1,4,2,0,3), (1,4,2,3,0), (1,4,3,0,2), (1,4,3,2,0), (2,0,1,3,4), (2,0,1,4,3), (2,0,3,1,4), (2,0,3,4,1), (2,0,4,1,3), (2,0,4,3,1), (2,1,0,3,4), (2,1,0,4,3), (2,1,3,0,4), (2,1,3,4,0), (2,1,4,0,3), (2,1,4,3,0), (2,3,0,1,4), (2,3,0,4,1), (2,3,1,0,4), (2,3,1,4,0), (2,3,4,0,1), (2,3,4,1,0), (2,4,0,1,3), (2,4,0,3,1), (2,4,1,0,3), (2,4,1,3,0), (2,4,3,0,1), (2,4,3,1,0), (3,0,1,2,4), (3,0,1,4,2), (3,0,2,1,4), (3,0,2,4,1), (3,0,4,1,2), (3,0,4,2,1), (3,1,0,2,4), (3,1,0,4,2)]
set_option maxRecDepth 16384 in
def perms5_80 : List (Nat × Nat × Nat × Nat × Nat) := [(3,1,2,0,4), (3,1,2,4,0), (3,1,4,0,2), (3,1,4,2,0), (3,2,0,1,4), (3,2,0,4,1), (3,2,1,0,4), (3,2,1,4,0), (3,2,4,0,1), (3,2,4,1,0), (3,4,0,1,2), (3,4,0,2,1), (3,4,1,0,2), (3,4,1,2,0), (3,4,2,0,1), (3,4,2,1,0), (4,0,1,2,3), (4,0,1,3,2), (4,0,2,1,3), (4,0,2,3,1), (4,0,3,1,2), (4,0,3,2,1), (4,1,0,2,3), (4,1,0,3,2), (4,1,2,0,3), (4,1,2,3,0), (4,1,3,0,2), (4,1,3,2,0), (4,2,0,1,3), (4,2,0,3,1), (4,2,1,0,3), (4,2,1,3,0), (4,2,3,0,1), (4,2,3,1,0), (4,3,0,1,2), (4,3,0,2,1), (4,3,1,0,2), (4,3,1,2,0), (4,3,2,0,1), (4,3,2,1,0)]
set_option maxRecDepth 16384 in
def perms5 : List (Nat × Nat × Nat × Nat × Nat) := perms5_0 ++ perms5_40 ++ perms5_80


 
set_option maxRecDepth 16384 in
def code5 (g : G6) (p0 p1 p2 p3 p4 : Nat) : Nat :=
  let c0 := g.trit p0 p1
  let c1 := c0 * 3 + g.trit p0 p2
  let c2 := c1 * 3 + g.trit p0 p3
  let c3 := c2 * 3 + g.trit p0 p4
  let c4 := c3 * 3 + g.trit p1 p2
  let c5 := c4 * 3 + g.trit p1 p3
  let c6 := c5 * 3 + g.trit p1 p4
  let c7 := c6 * 3 + g.trit p2 p3
  let c8 := c7 * 3 + g.trit p2 p4
  c8 * 3 + g.trit p3 p4

set_option maxRecDepth 16384 in
def canon5Code (g : G6) : Nat :=
  perms5.foldl (fun best (p0, p1, p2, p3, p4) => Nat.min best (code5 g p0 p1 p2 p3 p4)) 59049


set_option maxRecDepth 16384 in
def F5CanonTree_s0 : R8Tree (Nat) := (.node (.node (.leaf 0) (.leaf 856) (.leaf 1590) (.leaf 3222) (.leaf 4029) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 35) (.leaf 881) (.leaf 1617) (.leaf 3237) (.leaf 4055) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 62) (.leaf 911) (.leaf 1698) (.leaf 3275) (.leaf 6072) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 125) (.leaf 942) (.leaf 1797) (.leaf 3302) (.leaf 6207) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 760) (.leaf 1065) (.leaf 1824) (.leaf 3320) (.leaf 6316) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 770) (.leaf 1092) (.leaf 3039) (.leaf 3801) (.leaf 9872) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 796) (.leaf 1124) (.leaf 3077) (.leaf 3957) (.leaf 10192) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 834) (.leaf 1579) (.leaf 3197) (.leaf 4010) (.leaf 12877) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree_s1 : R8Tree (Nat) := (.node (.node (.leaf 1) (.leaf 857) (.leaf 1591) (.leaf 3223) (.leaf 4031) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 36) (.leaf 882) (.leaf 1619) (.leaf 3238) (.leaf 4083) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 66) (.leaf 912) (.leaf 1699) (.leaf 3279) (.leaf 6073) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 132) (.leaf 943) (.leaf 1799) (.leaf 3303) (.leaf 6208) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 761) (.leaf 1066) (.leaf 1826) (.leaf 3381) (.leaf 9832) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 771) (.leaf 1093) (.leaf 3041) (.leaf 3804) (.leaf 9943) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 797) (.leaf 1520) (.leaf 3156) (.leaf 3959) (.leaf 10592) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 835) (.leaf 1580) (.leaf 3198) (.leaf 4011) (.leaf 13022) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree_s2 : R8Tree (Nat) := (.node (.node (.leaf 4) (.leaf 858) (.leaf 1592) (.leaf 3224) (.leaf 4038) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 37) (.leaf 884) (.leaf 1644) (.leaf 3239) (.leaf 4098) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 67) (.leaf 913) (.leaf 1700) (.leaf 3280) (.leaf 6190) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 133) (.leaf 969) (.leaf 1818) (.leaf 3305) (.leaf 6218) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 764) (.leaf 1067) (.leaf 1845) (.leaf 3382) (.leaf 9833) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 773) (.leaf 1094) (.leaf 3048) (.leaf 3806) (.leaf 9944) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 798) (.leaf 1524) (.leaf 3157) (.leaf 3999) (.leaf 10601) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 849) (.leaf 1581) (.leaf 3199) (.leaf 4013) (.leaf 13120) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree_s3 : R8Tree (Nat) := (.node (.node (.leaf 5) (.leaf 859) (.leaf 1608) (.leaf 3228) (.leaf 4040) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 39) (.leaf 885) (.leaf 1645) (.leaf 3270) (.leaf 4101) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 68) (.leaf 915) (.leaf 1792) (.leaf 3282) (.leaf 6191) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 152) (.leaf 970) (.leaf 1819) (.leaf 3309) (.leaf 6225) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 765) (.leaf 1068) (.leaf 1847) (.leaf 3383) (.leaf 9836) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 791) (.leaf 1095) (.leaf 3049) (.leaf 3858) (.leaf 9960) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 800) (.leaf 1525) (.leaf 3190) (.leaf 4001) (.leaf 10662) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 850) (.leaf 1583) (.leaf 3200) (.leaf 4014) (.leaf 19669) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree_s4 : R8Tree (Nat) := (.node (.node (.leaf 8) (.leaf 861) (.leaf 1610) (.leaf 3230) (.leaf 4043) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 40) (.leaf 888) (.leaf 1668) (.leaf 3271) (.leaf 4112) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 71) (.leaf 916) (.leaf 1793) (.leaf 3284) (.leaf 6195) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 156) (.leaf 971) (.leaf 1820) (.leaf 3311) (.leaf 6227) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 766) (.leaf 1070) (.leaf 1851) (.leaf 3399) (.leaf 9841) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 792) (.leaf 1097) (.leaf 3066) (.leaf 3885) (.leaf 9961) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 822) (.leaf 1526) (.leaf 3191) (.leaf 4002) (.leaf 10673) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 851) (.leaf 1584) (.leaf 3201) (.leaf 4016) (.leaf 29524) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree_s5 : R8Tree (Nat) := (.node (.node (.leaf 13) (.leaf 862) (.leaf 1611) (.leaf 3231) (.leaf 4047) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 41) (.leaf 890) (.leaf 1669) (.leaf 3272) (.leaf 4124) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 120) (.leaf 917) (.leaf 1794) (.leaf 3291) (.leaf 6196) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 161) (.leaf 1062) (.leaf 1821) (.leaf 3312) (.leaf 6234) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 767) (.leaf 1089) (.leaf 1853) (.leaf 3400) (.leaf 9863) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 793) (.leaf 1116) (.leaf 3068) (.leaf 3887) (.leaf 10183) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 823) (.leaf 1527) (.leaf 3194) (.leaf 4004) (.leaf 10691) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 852) (.leaf 1585) (.leaf 3203) (.leaf 4017) (.leaf 59049) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree_s6 : R8Tree (Nat) := (.node (.node (.leaf 31) (.leaf 863) (.leaf 1613) (.leaf 3232) (.leaf 4049) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 42) (.leaf 909) (.leaf 1671) (.leaf 3273) (.leaf 4128) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 121) (.leaf 939) (.leaf 1795) (.leaf 3292) (.leaf 6198) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 241) (.leaf 1063) (.leaf 1822) (.leaf 3314) (.leaf 6236) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 768) (.leaf 1090) (.leaf 3036) (.leaf 3795) (.leaf 9866) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 794) (.leaf 1118) (.leaf 3072) (.leaf 3950) (.leaf 10184) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 825) (.leaf 1529) (.leaf 3195) (.leaf 4007) (.leaf 10916) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 854) (.leaf 1587) (.leaf 3220) (.leaf 4020) (.leaf 59049) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree_s7 : R8Tree (Nat) := (.node (.node (.leaf 32) (.leaf 879) (.leaf 1614) (.leaf 3233) (.leaf 4053) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 44) (.leaf 910) (.leaf 1672) (.leaf 3274) (.leaf 4130) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 123) (.leaf 940) (.leaf 1796) (.leaf 3300) (.leaf 6200) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 364) (.leaf 1064) (.leaf 1823) (.leaf 3318) (.leaf 6315) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 769) (.leaf 1091) (.leaf 3037) (.leaf 3797) (.leaf 9870) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 795) (.leaf 1122) (.leaf 3075) (.leaf 3953) (.leaf 10187) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 827) (.leaf 1578) (.leaf 3196) (.leaf 4008) (.leaf 10925) (.leaf 59049) (.leaf 59049) (.leaf 59049)) (.node (.leaf 855) (.leaf 1588) (.leaf 3221) (.leaf 4022) (.leaf 59049) (.leaf 59049) (.leaf 59049) (.leaf 59049)))
set_option maxRecDepth 16384 in
def F5CanonTree : R8Tree (Nat) := .node F5CanonTree_s0 F5CanonTree_s1 F5CanonTree_s2 F5CanonTree_s3 F5CanonTree_s4 F5CanonTree_s5 F5CanonTree_s6 F5CanonTree_s7

set_option maxRecDepth 16384 in
def checkCanon5Range (lo n : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | _, 0 => true
    | h5, k + 1 => (canon5Code (getF5G h5) == R8Tree.get3 59049 F5CanonTree h5) && go (h5 + 1) k
  go lo n

set_option maxRecDepth 16384 in
def checkCanon5DistinctPair (lo n : Nat) : Bool :=
  let rec goI : Nat → Nat → Bool
    | _, 0 => true
    | i, k + 1 =>
      let ci := R8Tree.get3 59049 F5CanonTree i
      let rec goJ : Nat → Bool
        | 0 => true
        | j + 1 => (ci != R8Tree.get3 59049 F5CanonTree j) && goJ j
      goJ i && goI (i + 1) k
  goI lo n


set_option maxRecDepth 16384 in
def apply5 (p0 p1 p2 p3 p4 i : Nat) : Nat :=
  match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4

set_option maxRecDepth 16384 in
def isAut5 (g : G6) (p0 p1 p2 p3 p4 : Nat) : Bool :=
  let f := apply5 p0 p1 p2 p3 p4
  let chk (u v : Nat) := g.edge (f u) (f v) == g.edge u v
  chk 0 1 && chk 0 2 && chk 0 3 && chk 0 4 &&
  chk 1 0 && chk 1 2 && chk 1 3 && chk 1 4 &&
  chk 2 0 && chk 2 1 && chk 2 3 && chk 2 4 &&
  chk 3 0 && chk 3 1 && chk 3 2 && chk 3 4 &&
  chk 4 0 && chk 4 1 && chk 4 2 && chk 4 3

set_option maxRecDepth 16384 in
def lookupF5Lam (l : List (Nat × SVal × Nat)) (r : Nat) : SVal × Nat :=
  match l with
  | [] => (⟨0,0⟩, 0)
  | (r', bv, yv) :: rest => if r' == r then (bv, yv) else lookupF5Lam rest r

set_option maxRecDepth 16384 in
def lookupF5Beta (l : List (Nat × Nat × Nat)) (r0 r1 : Nat) : Nat :=
  match l with
  | [] => 0
  | (a, b, yv) :: rest => if a == r0 && b == r1 then yv else lookupF5Beta rest r0 r1

set_option maxRecDepth 16384 in
def lookupF5T3 (l : List (Nat × Nat × Nat × Nat × Nat × Bool)) (r0 r1 r2 : Nat) : Nat × Nat × Bool :=
  match l with
  | [] => (0, 0, false)
  | (t, a, b, c, yv, ic) :: rest =>
    if a == r0 && b == r1 && c == r2 then (t, yv, ic) else lookupF5T3 rest r0 r1 r2

set_option maxRecDepth 16384 in
def lookupF5P5 (l : List (Nat × Nat)) (v : Nat) : Nat :=
  match l with
  | [] => 0
  | (v', yw) :: rest => if v' == v then yw else lookupF5P5 rest v

set_option maxRecDepth 16384 in
def otherTwo5 (r0 r1 r2 : Nat) : Nat × Nat :=
  let rec find (k : Nat) (acc : List Nat) : List Nat :=
    match k with
    | 0 => acc
    | m + 1 => find m (if m != r0 && m != r1 && m != r2 then m :: acc else acc)
  match find 5 [] with
  | [a, b] => (a, b)
  | _ => (0, 0)

set_option maxRecDepth 16384 in
def checkF5TablesOne (h5 : Nat) : Bool :=
  let g := getF5G h5
  let lam := R8Tree.get3 [] F5LamTree h5
  let beta := R8Tree.get3 [] F5BetaTree h5
  let t3l := R8Tree.get3 [] F5T3Tree h5
  let p5l := R8Tree.get3 [] F5P5Tree h5
  
  
  let okLam := (lam.map (fun x => x.1) == [0, 1, 2, 3, 4])
  
  let okBeta := beta.all (fun (r0, r1, _) => r0 < 5 && r1 < 5 && g.edge r1 r0) &&
    (beta.map (fun (r0, r1, _) => r0 * 5 + r1)).eraseDups.length == beta.length
  
  let okT3 := t3l.all (fun (t, r0, r1, r2, _, ic) =>
      r0 < 5 && r1 < 5 && r2 < 5 && r0 != r1 && r0 != r2 && r1 != r2 &&
      (t == 2 || t == 5) && g.code3 r0 r1 r2 == sig3Code t &&
      let (a, b) := otherTwo5 r0 r1 r2
      ic == (g.edge r0 a && g.edge r1 a && g.edge r2 a &&
             g.edge r0 b && g.edge r1 b && g.edge r2 b &&
             !g.edge a b && !g.edge b a)) &&
    (t3l.map (fun (_, r0, r1, r2, _, _) => r0 * 25 + r1 * 5 + r2)).eraseDups.length == t3l.length
  
  let okT3ChiComplete := perms5.all (fun (r0, r1, r2, a, b) =>
    let cc := g.code3 r0 r1 r2
    if (cc == 12 || cc == 13) &&
       g.edge r0 a && g.edge r1 a && g.edge r2 a &&
       g.edge r0 b && g.edge r1 b && g.edge r2 b &&
       !g.edge a b && !g.edge b a then
      (lookupF5T3 t3l r0 r1 r2).2.2
    else true)
  
  let okP5 := p5l.all (fun (v, _) =>
      v < 5 && ([0,1,2,3,4].all (fun r => r == v || g.edge r v))) &&
    (p5l.map (fun (v, _) => v)).eraseDups.length == p5l.length &&
    ([0,1,2,3,4] : List Nat).all (fun v =>
      let isSink := [0,1,2,3,4].all (fun r => r == v || g.edge r v)
      if !isSink then lookupF5P5 p5l v == 0
      else
        let s := List.foldl (fun (acc : Nat) (p : Nat × Nat × Nat × Nat × Nat) =>
          let (p0, p1, p2, p3, p4) := p
          if p0 == v then acc + R8Tree.get4 0 YP5CodeTree (g.code4 p1 p2 p3 p4) else acc) 0 perms5
        s == lookupF5P5 p5l v)
  
  let okAut := perms5.all (fun (p0, p1, p2, p3, p4) =>
    if !isAut5 g p0 p1 p2 p3 p4 then true
    else
      let f := apply5 p0 p1 p2 p3 p4
      let invLam := [0,1,2,3,4].all (fun r => lookupF5Lam lam (f r) == lookupF5Lam lam r)
      let invBeta := beta.all (fun (r0, r1, yv) => lookupF5Beta beta (f r0) (f r1) == yv)
      let invT3 := t3l.all (fun (t, r0, r1, r2, yv, ic) => lookupF5T3 t3l (f r0) (f r1) (f r2) == (t, yv, ic))
      let invP5 := p5l.all (fun (v, yw) => lookupF5P5 p5l (f v) == yw)
      invLam && invBeta && invT3 && invP5)
  okLam && okBeta && okT3 && okT3ChiComplete && okP5 && okAut

set_option maxRecDepth 16384 in
def checkF5TablesRange (lo n : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | _, 0 => true
    | h5, k + 1 => checkF5TablesOne h5 && go (h5 + 1) k
  go lo n


 
set_option maxRecDepth 16384 in
def evalRaw5At (g : G6) (p0 p1 p2 p3 p4 : Nat) : ABVal :=
  
  let i3a := R8Tree.get2 0 F3LamIdxTree (g.code3 p0 p1 p2)
  let i3b := R8Tree.get2 0 F3LamIdxTree (g.code3 p0 p3 p4)
  let acc : ABVal := ABVal.zero.addA (PSD.Qfn_f5_lam i3a i3b)
  
  let acc :=
    if g.edge p1 p0 && g.edge p2 p0 && g.edge p3 p0 then
      let yi := R8Tree.get2 0 YInd4CodeTree (g.code3 p1 p2 p3)
      if yi == 0 then acc
      else
        let anyIn := g.edge p4 p0 || g.edge p4 p1 || g.edge p4 p2 || g.edge p4 p3
        let allOut := g.edge p0 p4 && g.edge p1 p4 && g.edge p2 p4 && g.edge p3 p4
        let acc := if !anyIn && !allOut then acc.addApos yi else acc
        if !allOut then acc.addBneg yi else acc
    else acc
  
  let c012 := g.code3 p0 p1 p2
  let tOpt : Option Nat :=
    if c012 == 0 then some 0 else if c012 == 9 then some 1 else if c012 == 12 then some 2
    else if c012 == 21 then some 3 else if c012 == 24 then some 4 else if c012 == 13 then some 5
    else none
  let acc :=
    match tOpt with
    | none => acc
    | some t =>
      let cx := g.code4_3 p0 p1 p2 p3
      let cy := g.code4_3 p0 p1 p2 p4
      let acc :=
        if t == 2 || t == 5 then
          let y3 := if t == 2 then yInd3_2 else yInd3_5
          let acc :=
            if y3 == 0 then acc
            else
              let anyIn3 := g.edge p3 p0 || g.edge p3 p1 || g.edge p3 p2
              let allOut3 := g.edge p0 p3 && g.edge p1 p3 && g.edge p2 p3
              let acc := if !anyIn3 && !allOut3 then acc.addApos y3 else acc
              if !allOut3 then acc.addBneg y3 else acc
          let anyIn4 := g.edge p4 p0 || g.edge p4 p1 || g.edge p4 p2
          let allOut4 := g.edge p0 p4 && g.edge p1 p4 && g.edge p2 p4
          let yg := R8Tree.get2 0 (if t == 2 then YInd3G_2Tree else YInd3G_5Tree) cx
          let acc :=
            if yg == 0 then acc
            else
              let acc := if !anyIn4 && !allOut4 then acc.addApos yg else acc
              if !allOut4 then acc.addBneg yg else acc
          let (pi, mui) := R8Tree.get2 (0, 0) (if t == 2 then G2T3_2PMuTree else G2T3_5PMuTree) cx
          let acc := acc.addApos pi
          let acc := if !anyIn4 && !allOut4 then acc.addApos mui else acc
          acc.addBneg mui
        else acc
      List.foldl (fun (a : ABVal) (grp : Nat × Nat × List (Nat × Nat)) =>
        let (tm, rm, hw) := grp
        List.foldl (fun (a' : ABVal) (p : Nat × Nat) =>
          let (hx, yi) := p
          if hx == cx then
            let a' := if bitNat rm cy then a'.addApos yi else a'
            if !bitNat tm cy then a'.addBneg yi else a'
          else a') a hw) acc (getCond3Groups t)
  
  let c0123 := g.code4 p0 p1 p2 p3
  let anyIn1 := g.edge p4 p0
  let allOut1 := g.edge p0 p4
  let y1 := R8Tree.get4 0 YInd1Tree c0123
  let acc :=
    if y1 == 0 then acc
    else
      let acc := if !anyIn1 && !allOut1 then acc.addApos y1 else acc
      if !allOut1 then acc.addBneg y1 else acc
  let (p1v, mu1) := R8Tree.get4 (0, 0) G2Lam4PMuTree c0123
  let acc := acc.addApos p1v
  let acc := if !anyIn1 && !allOut1 then acc.addApos mu1 else acc
  let acc := acc.addBneg mu1
  
  if g.edge p1 p0 then
    let cb := g.code4_2 p0 p1 p2 p3
    let anyIn2 := g.edge p4 p0 || g.edge p4 p1
    let allOut2 := g.edge p0 p4 && g.edge p1 p4
    let y2 := R8Tree.get3 0 YInd2Tree cb
    let acc :=
      if y2 == 0 then acc
      else
        let acc := if !anyIn2 && !allOut2 then acc.addApos y2 else acc
        if !allOut2 then acc.addBneg y2 else acc
    let (p2v, mu2) := R8Tree.get3 (0, 0) G2Beta4PMuTree cb
    let acc := acc.addApos p2v
    let acc := if !anyIn2 && !allOut2 then acc.addApos mu2 else acc
    acc.addBneg mu2
  else acc

set_option maxRecDepth 16384 in
def evalRaw5Sum (g : G6) : ABVal :=
  perms5.foldl (fun acc (p0, p1, p2, p3, p4) => acc.add (evalRaw5At g p0 p1 p2 p3 p4)) ABVal.zero

set_option maxRecDepth 16384 in
def checkA5B5One (h5 : Nat) : Bool :=
  let v := evalRaw5Sum (getF5G h5)
  let a5 := R8Tree.get3 ⟨0,0⟩ A5Tree h5
  let b5 := R8Tree.get3 ⟨0,0⟩ B5Tree h5
  Nat.beq (v.ap + a5.neg) (v.an + a5.pos) && Nat.beq (v.bp + b5.neg) (v.bn + b5.pos)

set_option maxRecDepth 16384 in
def checkA5B5Range (lo n : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | _, 0 => true
    | h5, k + 1 => checkA5B5One h5 && go (h5 + 1) k
  go lo n


end HknPort.CH96a.CertData
