import Conjectures.TriangleLogSaving.Nc03.AdjAll

namespace NC03Core

def full171 : Nat := (1 <<< 171) - 1

def modAdd (a b : Nat) : Nat :=
  let s := a + b
  if s >= qmodVal then s - qmodVal else s

def modSub (a b : Nat) : Nat :=
  if a >= b then a - b else a + qmodVal - b

def modMul (a b : Nat) : Nat := (a * b) % qmodVal

def intToMod (z : Int) : Nat :=
  let r := z % (qmodVal : Int)
  if r < 0 then (r + (qmodVal : Int)).toNat else r.toNat

def modNeg (a : Nat) : Nat := if a == 0 then 0 else qmodVal - a

def det2Mod (a b c d : Nat) : Nat :=
  modSub (modMul a d) (modMul b c)

def det3Mod (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Nat :=
  modAdd
    (modSub (modMul a0 (det2Mod b1 b2 c1 c2)) (modMul a1 (det2Mod b0 b2 c0 c2)))
    (modMul a2 (det2Mod b0 b1 c0 c1))

def det4Mod
    (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : Nat) : Nat :=
  let t0 := modMul r00 (det3Mod r11 r12 r13 r21 r22 r23 r31 r32 r33)
  let t1 := modMul r01 (det3Mod r10 r12 r13 r20 r22 r23 r30 r32 r33)
  let t2 := modMul r02 (det3Mod r10 r11 r13 r20 r21 r23 r30 r31 r33)
  let t3 := modMul r03 (det3Mod r10 r11 r12 r20 r21 r22 r30 r31 r32)
  modSub (modAdd (modSub t0 t1) t2) t3

def bitsAbove (m lo : Nat) : List Nat :=
  let rec go : Nat -> List Nat -> List Nat
    | 0, acc => acc
    | k + 1, acc =>
      if lo <= k && m.testBit k then go k (k :: acc) else go k acc
  go 175 []

def uMaskA : Nat := 0x286d6c2864c73a29d624ac10b72aba271796bd9baf7
def uMaskB : Nat := 0x3ab89c213f5efc483a899549a65a17550e3f3966ecf

def checkUMasks03 : Bool :=
  (uMaskA == (colMask 17 ^^^ colMask 43 ^^^ colMask 148)) &&
  (uMaskB == (colMask 76 ^^^ colMask 120 ^^^ colMask 121))

def uCoefCalc (uMask c : Nat) : Int :=
  if c < 171 then
    let rec loop : Nat -> Int -> Int
      | 0, acc => acc
      | x + 1, acc =>
        let s : Int := if uMask.testBit x then -1 else 1
        loop x (acc + s * adjVal x c)
    loop 171 0
  else 0

def uCoefTabA (c : Nat) : Int := if c<175 then if c<87 then if c<43 then if c<21 then if c<10 then if c<5 then if c<2 then if c<1 then (96495516) else (-71642300) else if c<3 then (13566252) else if c<4 then (8522620) else (10444540) else if c<7 then if c<6 then (47403660) else (20561020) else if c<8 then (-5313620) else if c<9 then (42343176) else (40276584) else if c<15 then if c<12 then if c<11 then (-12230376) else (-53434396) else if c<13 then (140247224) else if c<14 then (54000492) else (-3906852) else if c<18 then if c<16 then (-17738956) else if c<17 then (5789560) else (-23961568) else if c<19 then (-30859404) else if c<20 then (59348428) else (41009008) else if c<32 then if c<26 then if c<23 then if c<22 then (5414548) else (67613696) else if c<24 then (34259144) else if c<25 then (-18949924) else (3334184) else if c<29 then if c<27 then (-22583884) else if c<28 then (71633360) else (-86426340) else if c<30 then (66909568) else if c<31 then (7457164) else (19246964) else if c<37 then if c<34 then if c<33 then (23613700) else (-13349468) else if c<35 then (-58672944) else if c<36 then (30997076) else (4683800) else if c<40 then if c<38 then (52809460) else if c<39 then (43872180) else (66702768) else if c<41 then (-121553388) else if c<42 then (-51914852) else (29506620) else if c<65 then if c<54 then if c<48 then if c<45 then if c<44 then (48001756) else (-20187464) else if c<46 then (44694232) else if c<47 then (31151736) else (2775212) else if c<51 then if c<49 then (-77024420) else if c<50 then (-3493380) else (-42795808) else if c<52 then (-35981880) else if c<53 then (23442540) else (-5623596) else if c<59 then if c<56 then if c<55 then (50466152) else (-59927736) else if c<57 then (-117692828) else if c<58 then (68963664) else (-9874788) else if c<62 then if c<60 then (17572588) else if c<61 then (-75023212) else (-33085976) else if c<63 then (-2160444) else if c<64 then (59757720) else (-68358752) else if c<76 then if c<70 then if c<67 then if c<66 then (-22970068) else (15784516) else if c<68 then (62221588) else if c<69 then (-106439124) else (-37677992) else if c<73 then if c<71 then (6766760) else if c<72 then (10226612) else (50388976) else if c<74 then (64242948) else if c<75 then (44839212) else (-25879260) else if c<81 then if c<78 then if c<77 then (3335156) else (-66080520) else if c<79 then (-99675004) else if c<80 then (1680096) else (34570492) else if c<84 then if c<82 then (-16804480) else if c<83 then (82060880) else (-36756764) else if c<85 then (-130994864) else if c<86 then (82694348) else (25551416) else if c<131 then if c<109 then if c<98 then if c<92 then if c<89 then if c<88 then (13368960) else (13416700) else if c<90 then (7328376) else if c<91 then (14744796) else (35152700) else if c<95 then if c<93 then (-40866012) else if c<94 then (-27120016) else (47659348) else if c<96 then (53903256) else if c<97 then (-105496336) else (-31041428) else if c<103 then if c<100 then if c<99 then (14662824) else (20198156) else if c<101 then (29857212) else if c<102 then (45120416) else (6415112) else if c<106 then if c<104 then (-7660796) else if c<105 then (-55602800) else (13836548) else if c<107 then (-84479560) else if c<108 then (12592140) else (27606128) else if c<120 then if c<114 then if c<111 then if c<110 then (-23826000) else (37738976) else if c<112 then (-54555160) else if c<113 then (-73723408) else (60469904) else if c<117 then if c<115 then (7363576) else if c<116 then (17083088) else (-51961404) else if c<118 then (-22707256) else if c<119 then (36267132) else (34135948) else if c<125 then if c<122 then if c<121 then (-44938124) else (11498916) else if c<123 then (35007104) else if c<124 then (65040052) else (-128606104) else if c<128 then if c<126 then (-28567836) else if c<127 then (5698088) else (2685408) else if c<129 then (26812236) else if c<130 then (23093444) else (25981956) else if c<153 then if c<142 then if c<136 then if c<133 then if c<132 then (-51659784) else (-5521868) else if c<134 then (25102616) else if c<135 then (-69948384) else (-11421564) else if c<139 then if c<137 then (59704568) else if c<138 then (-6303880) else (20218044) else if c<140 then (-41282692) else if c<141 then (-67182896) else (106829316) else if c<147 then if c<144 then if c<143 then (8798064) else (51819504) else if c<145 then (-45185844) else if c<146 then (-32031384) else (1294524) else if c<150 then if c<148 then (-7330972) else if c<149 then (-47419856) else (-19981764) else if c<151 then (13070508) else if c<152 then (45063612) else (-110789888) else if c<164 then if c<158 then if c<155 then if c<154 then (-36761032) else (41974240) else if c<156 then (5930892) else if c<157 then (31762940) else (37260300) else if c<161 then if c<159 then (45458380) else if c<160 then (-48300032) else (-10416384) else if c<162 then (21531180) else if c<163 then (-41753932) else (-15044084) else if c<169 then if c<166 then if c<165 then (68385856) else (-1760132) else if c<167 then (10199904) else if c<168 then (-42326592) else (-71710584) else if c<172 then if c<170 then (56062292) else if c<171 then (8981060) else (0) else if c<173 then (0) else if c<174 then (0) else (0) else 0

def uCoefTabB (c : Nat) : Int := if c<175 then if c<87 then if c<43 then if c<21 then if c<10 then if c<5 then if c<2 then if c<1 then (-75568324) else (26409420) else if c<3 then (-8200012) else if c<4 then (-17762444) else (-18927036) else if c<7 then if c<6 then (-54686276) else (-30471052) else if c<8 then (-1399372) else if c<9 then (-63659812) else (-24077940) else if c<15 then if c<12 then if c<11 then (-12923588) else (29698420) else if c<13 then (-126398532) else if c<14 then (-58984900) else (-9987732) else if c<18 then if c<16 then (-958140) else if c<17 then (-11022612) else (8863276) else if c<19 then (26854876) else if c<20 then (-61062668) else (-37722164) else if c<32 then if c<26 then if c<23 then if c<22 then (-22918276) else (-75718012) else if c<24 then (-28283284) else if c<25 then (-6981916) else (-5200004) else if c<29 then if c<27 then (-4414252) else if c<28 then (-77697484) else (43679064) else if c<30 then (-39726104) else if c<31 then (-23719696) else (-10956352) else if c<37 then if c<34 then if c<33 then (-22128568) else (5338344) else if c<35 then (45553464) else if c<36 then (-23092960) else (-4015176) else if c<40 then if c<38 then (-36206896) else if c<39 then (-35433904) else (-42551520) else if c<41 then (100044560) else if c<42 then (37206752) else (-9826960) else if c<65 then if c<54 then if c<48 then if c<45 then if c<44 then (-38121424) else (21881992) else if c<46 then (-51650016) else if c<47 then (-35219712) else (-2185744) else if c<51 then if c<49 then (60176072) else if c<50 then (11348304) else (46835448) else if c<52 then (20935552) else if c<53 then (-12319472) else (1181488) else if c<59 then if c<56 then if c<55 then (-40452104) else (61694336) else if c<57 then (96726520) else if c<58 then (-41681728) else (-3074280) else if c<62 then if c<60 then (-14624720) else if c<61 then (48948064) else (42758936) else if c<63 then (5516368) else if c<64 then (-48418920) else (82691576) else if c<76 then if c<70 then if c<67 then if c<66 then (9616200) else (2734336) else if c<68 then (-52349440) else if c<69 then (90256232) else (38815568) else if c<73 then if c<71 then (-1948232) else if c<72 then (333872) else (-31935552) else if c<74 then (-42248008) else if c<75 then (-53376048) else (26992416) else if c<81 then if c<78 then if c<77 then (-6047360) else (56627208) else if c<79 then (88255024) else if c<80 then (-2838704) else (-6480232) else if c<84 then if c<82 then (5802104) else if c<83 then (-44533016) else (44984896) else if c<85 then (90832456) else if c<86 then (-48111184) else (-39001072) else if c<131 then if c<109 then if c<98 then if c<92 then if c<89 then if c<88 then (-5874264) else (-4254096) else if c<90 then (3229424) else if c<91 then (-12831896) else (-26317280) else if c<95 then if c<93 then (53642688) else if c<94 then (14146352) else (-30689208) else if c<96 then (-35580424) else if c<97 then (82290120) else (31738432) else if c<103 then if c<100 then if c<99 then (-2954776) else (-21270128) else if c<101 then (-24246552) else if c<102 then (-39654560) else (-22513216) else if c<106 then if c<104 then (10627760) else if c<105 then (39088368) else (462616) else if c<107 then (66189816) else if c<108 then (-11529672) else (-11278432) else if c<120 then if c<114 then if c<111 then if c<110 then (14557488) else (-20904752) else if c<112 then (58786640) else if c<113 then (46027080) else (-32008768) else if c<117 then if c<115 then (-17254160) else if c<116 then (-19812056) else (39186224) else if c<118 then (19260384) else if c<119 then (-18787296) else (-35860264) else if c<125 then if c<122 then if c<121 then (43709864) else (-18369208) else if c<123 then (-22484616) else if c<124 then (-50621208) else (109630752) else if c<128 then if c<126 then (29459848) else if c<127 then (-1938112) else (-4120248) else if c<129 then (-20984656) else if c<130 then (-21178784) else (-21753160) else if c<153 then if c<142 then if c<136 then if c<133 then if c<132 then (39279064) else (-4458520) else if c<134 then (-12248984) else if c<135 then (65625912) else (-5506512) else if c<139 then if c<137 then (-42598776) else if c<138 then (1966096) else (-4713720) else if c<140 then (42632568) else if c<141 then (49868896) else (-68123176) else if c<147 then if c<144 then if c<143 then (-9393824) else (-36074016) else if c<145 then (36090208) else if c<146 then (35844424) else (8892400) else if c<150 then if c<148 then (8770256) else if c<149 then (45162920) else (1508848) else if c<151 then (3631936) else if c<152 then (-25034416) else (78307592) else if c<164 then if c<158 then if c<155 then if c<154 then (39999080) else (-33125928) else if c<156 then (-7729040) else if c<157 then (-22822448) else (-36999600) else if c<161 then if c<159 then (-44659648) else if c<160 then (36241568) else (4731320) else if c<162 then (-6969864) else if c<163 then (37149464) else (7885680) else if c<169 then if c<166 then if c<165 then (-48243800) else (-9229880) else if c<167 then (-1129128) else if c<168 then (42212720) else (50129992) else if c<172 then if c<170 then (-29470584) else if c<171 then (-11151624) else (0) else if c<173 then (0) else if c<174 then (0) else (0) else 0


def checkReplMono03 (uMask : Nat) : Bool :=
  replList.all (fun r =>
    let mr := rowMask r
    let inter := mr &&& uMask
    ((inter == 0) || (inter == mr)) && (mr != 0) && (uMask != mr) &&
    (uMask != (full171 ^^^ mr)) && (inter != uMask))

def checkRow60Mono03 : Bool :=
  let mr := rowMask 60
  let check := fun uMask =>
    let inter := mr &&& uMask
    ((inter == 0) || (inter == mr)) && (mr != 0) && (uMask != mr) &&
    (uMask != (full171 ^^^ mr)) && (inter != uMask)
  check uMaskA && check uMaskB

-- Store K mod qmodVal once for super-fast kernel checks!
def kMod (r j : Nat) : Nat := intToMod (kVal r j)

-- Exact 4x3 cofactor left-null vector mod qmodVal!
def c3NullVec (i j k : Nat) : Nat × Nat × Nat × Nat :=
  let m (r c : Nat) := kMod r c
  let w0 := det3Mod (m 1 i) (m 1 j) (m 1 k) (m 2 i) (m 2 j) (m 2 k) (m 3 i) (m 3 j) (m 3 k)
  let w1 := modNeg (det3Mod (m 0 i) (m 0 j) (m 0 k) (m 2 i) (m 2 j) (m 2 k) (m 3 i) (m 3 j) (m 3 k))
  let w2 := det3Mod (m 0 i) (m 0 j) (m 0 k) (m 1 i) (m 1 j) (m 1 k) (m 3 i) (m 3 j) (m 3 k)
  let w3 := modNeg (det3Mod (m 0 i) (m 0 j) (m 0 k) (m 1 i) (m 1 j) (m 1 k) (m 2 i) (m 2 j) (m 2 k))
  (w0, w1, w2, w3)

def c4NullVec (uTab : Nat -> Int) (i j k l : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let m (r c : Nat) := if r < 4 then kMod r c else intToMod (uTab c)
  let d4 (r0 r1 r2 r3 : Nat) :=
    det4Mod
      (m r0 i) (m r0 j) (m r0 k) (m r0 l)
      (m r1 i) (m r1 j) (m r1 k) (m r1 l)
      (m r2 i) (m r2 j) (m r2 k) (m r2 l)
      (m r3 i) (m r3 j) (m r3 k) (m r3 l)
  (d4 1 2 3 4, modNeg (d4 0 2 3 4), d4 0 1 3 4, modNeg (d4 0 1 2 4), d4 0 1 2 3)

def checkC0All : Bool :=
  rangeAll 175 (fun e => (kMod 0 e != 0) || (kMod 1 e != 0) || (kMod 2 e != 0) || (kMod 3 e != 0))

def checkC1For (i : Nat) : Bool :=
  rangeSliceAll (i + 1) (175 - (i + 1)) (fun e =>
    let a0 := kMod 0 i; let b0 := kMod 0 e
    let a1 := kMod 1 i; let b1 := kMod 1 e
    let a2 := kMod 2 i; let b2 := kMod 2 e
    let a3 := kMod 3 i; let b3 := kMod 3 e
    (det2Mod a0 b0 a1 b1 != 0) || (det2Mod a0 b0 a2 b2 != 0) || (det2Mod a0 b0 a3 b3 != 0) ||
    (det2Mod a1 b1 a2 b2 != 0) || (det2Mod a1 b1 a3 b3 != 0) || (det2Mod a2 b2 a3 b3 != 0))

def checkC2For (i : Nat) : Bool :=
  let mi := adjG i
  (bitsAbove mi (i + 1)).all (fun j =>
    let a0 := kMod 0 i; let b0 := kMod 0 j
    let a1 := kMod 1 i; let b1 := kMod 1 j
    let a2 := kMod 2 i; let b2 := kMod 2 j
    let a3 := kMod 3 i; let b3 := kMod 3 j
    let (r0, r1, s0, s1) :=
      if det2Mod a0 b0 a1 b1 != 0 then (0, 1, 2, 3)
      else if det2Mod a0 b0 a2 b2 != 0 then (0, 2, 1, 3)
      else if det2Mod a0 b0 a3 b3 != 0 then (0, 3, 1, 2)
      else if det2Mod a1 b1 a2 b2 != 0 then (1, 2, 0, 3)
      else if det2Mod a1 b1 a3 b3 != 0 then (1, 3, 0, 2)
      else (2, 3, 0, 1)
    rangeAll 175 (fun e =>
      if e == i || e == j then true
      else
        (det3Mod (kMod r0 i) (kMod r0 j) (kMod r0 e) (kMod r1 i) (kMod r1 j) (kMod r1 e) (kMod s0 i) (kMod s0 j) (kMod s0 e) != 0) ||
        (det3Mod (kMod r0 i) (kMod r0 j) (kMod r0 e) (kMod r1 i) (kMod r1 j) (kMod r1 e) (kMod s1 i) (kMod s1 j) (kMod s1 e) != 0)))

def checkC3For (i : Nat) : Bool :=
  let mi := adjG i
  (bitsAbove mi (i + 1)).all (fun j =>
    let mij := mi &&& adjG j
    (bitsAbove mij (j + 1)).all (fun k =>
      let (w0, w1, w2, w3) := c3NullVec i j k
      (w0 != 0 || w1 != 0 || w2 != 0 || w3 != 0) &&
      rangeAll 175 (fun e =>
        if e == i || e == j || e == k then true
        else if i == 60 && j == 121 && k == 143 && e == 85 then true
        else
          let s := modAdd (modAdd (modMul w0 (kMod 0 e)) (modMul w1 (kMod 1 e)))
                          (modAdd (modMul w2 (kMod 2 e)) (modMul w3 (kMod 3 e)))
          s != 0)))

def checkNo5AndRepl (i : Nat) : Bool :=
  let mi := adjG i
  (bitsAbove mi (i + 1)).all (fun j =>
    let mij := mi &&& adjG j
    (bitsAbove mij (j + 1)).all (fun k =>
      let mijk := mij &&& adjG k
      (bitsAbove mijk (k + 1)).all (fun l =>
        let mijkl := mijk &&& adjG l
        (bitsAbove mijkl (l + 1)).isEmpty && (isRepl i || isRepl j || isRepl k || isRepl l))))

def checkC4For (uTab : Nat -> Int) (i : Nat) : Bool :=
  let mi := adjG i
  (bitsAbove mi (i + 1)).all (fun j =>
    let mij := mi &&& adjG j
    (bitsAbove mij (j + 1)).all (fun k =>
      let mijk := mij &&& adjG k
      (bitsAbove mijk (k + 1)).all (fun l =>
        let (w0, w1, w2, w3, w4) := c4NullVec uTab i j k l
        (w0 != 0 || w1 != 0 || w2 != 0 || w3 != 0 || w4 != 0) &&
        rangeAll 175 (fun e =>
          if e == i || e == j || e == k || e == l then true
          else
            let s := modAdd
              (modAdd (modAdd (modMul w0 (kMod 0 e)) (modMul w1 (kMod 1 e)))
                      (modAdd (modMul w2 (kMod 2 e)) (modMul w3 (kMod 3 e))))
              (modMul w4 (intToMod (uTab e)))
            s != 0))))

def checkExc60 (uTab : Nat -> Int) : Bool :=
  det4Mod
    (kMod 0 60) (kMod 0 121) (kMod 0 143) (kMod 0 85)
    (kMod 1 60) (kMod 1 121) (kMod 1 143) (kMod 1 85)
    (kMod 2 60) (kMod 2 121) (kMod 2 143) (kMod 2 85)
    (intToMod (uTab 60)) (intToMod (uTab 121)) (intToMod (uTab 143)) (intToMod (uTab 85)) != 0

-- Fast lower bound checker for NC03 (e = 174, 0 leftovers, early exit!)
end NC03Core
