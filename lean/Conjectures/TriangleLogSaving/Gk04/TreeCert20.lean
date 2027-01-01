import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m9_11_60 : List CertTree :=
[(P 0x5e5d),(P 0x615e5d58),(P 0x62615b5a54)]

theorem checkHp1_m9_11_60 : checkKAll (-9) (62) 11 60 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 60)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_60 = true := by rfl

def hp1Cert_m9_11_66 : List CertTree :=
[(P 0x63615857555451)]

theorem checkHp1_m9_11_66 : checkKAll (-9) (68) 11 66 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 66)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_66 = true := by rfl

def hp1Cert_m9_11_74 : List CertTree :=
[(B 0x56524d 35 (P 0x61) (P 0x619164)),(B 0x5d544f4e4d494544 35 (P 0x655a) (P 0x685a4c)),(B 0x565452514d4c49 26 D (P 0x7257))]

theorem checkHp1_m9_11_74 : checkKAll (-9) (76) 11 74 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 74)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_74 = true := by rfl

def hp1Cert_m9_11_80 : List CertTree :=
[(B 0x5550 26 (P 0x675b) (P 0x58)),(P 0x5f5d55504e4c494745),(B 0x5a55504c 26 D (P 0x5c5749)),(P 0x555250)]

theorem checkHp1_m9_11_80 : checkKAll (-9) (82) 11 80 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 80)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_80 = true := by rfl

def hp1Cert_m9_11_81 : List CertTree :=
[(B 0x4b46 60 (B 0x5248 35 (P 0x5a49) (P 0x73645d5a)) D),(P 0x6e625f5855),(B 0x564b49464542 39 (B 0x6b6562554c 26 D (B 0 35 D (B 0 44 (P 0x63) (B 0 59 D (B 0 66 D (B 0 60 (X 0 LeafCert.inExtraK0) D)))))) (P 0x6362956865)),(B 0x504746423e 60 (P 0x4e4b) D)]

theorem checkHp1_m9_11_81 : checkKAll (-9) (83) 11 81 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 81)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_81 = true := by rfl

def hp1Cert_m9_11_86 : List CertTree :=
[(B 0x59564a 60 (P 0x5d) D),(B 0x5e594f4a494846434241 60 (P 0x4b) D),(P 0x55524a),(P 0x5956544a4846),(B 0x56524a4946454241 35 (P 0x5e584c43) (P 0x735b4c)),(B 0x554a4948 35 D (P 0x6458)),(B 0x95594b4a4542413d 26 D (P 0x6f574943))]

theorem checkHp1_m9_11_86 : checkKAll (-9) (88) 11 86 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 86)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_86 = true := by rfl

def hp1Cert_m9_11_95 : List CertTree :=
[(B 0x3c383733312f 60 (P 0x5753524f48afaca9a8604e) D),(P 0x5ba05854514c4846453d3a39383733312f),(P 0x5e53524d49464541403a3938),(B 0x52484541 26 (P 0x5b) (P 0x5b)),(P 0x504e4c4645),(P 0x4d),(B 0x534d45413d3938 60 (P 0x574e4642) D),(B 0x48453d3a393833312f 35 (P 0x826c585352464037) (P 0x736462544c4637)),(B 0x464542413d 60 (P 0x534e) D)]

theorem checkHp1_m9_11_95 : checkKAll (-9) (97) 11 95 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 95)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_95 = true := by rfl

def hp1Cert_m9_11_96 : List CertTree :=
[(B 0x3c3a3937363433 60 (B 0xa160 35 (P 0x4c4b4945434240) (P 0x695d5a4b)) D),(B 0x63544b 30 (P 0x5f5b) (P 0x4c)),(P 0x826b64605d58514945),(P 0x888684725149),(B 0x6256524c494544 60 (P 0x645d5b4e) D),(B 0x5045433e3c 60 (P 0x6b5f4e) D),(B 0x63544b 30 (P 0x6e5f) (P 0x4c)),(B 0x594a453c3736 30 (P 0x463d) (P 0x74543d)),(B 0x38332f 60 (B 0x53b0afa9a8604e 30 (P 0x4d4c4b47) (P 0x625c)) D)]

theorem checkHp1_m9_11_96 : checkKAll (-9) (98) 11 96 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 96)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 96)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 96)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_96 = true := by rfl

def hp1Cert_m9_11_105 : List CertTree :=
[(B 0x3f3c3a363331302e 26 (P 0x463d393734) (B 0x4839 95 (P 0x5e534d414038) (B 0x3734 60 (P 0x5f57) D))),(P 0x49484543403f3c3a3937),(P 0x484745),(B 0x9762534d45403f3c3a3837 66 (P 0x51) (P 0x6b))]

theorem checkHp1_m9_11_105 : checkKAll (-9) (107) 11 105 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 105)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 105)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 105)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_105 = true := by rfl

def hp1Cert_m9_11_116 : List CertTree :=
[(B 0x3e2c2b28252423 30 (P 0x6e5f534744413b38373632) (B 0x4738 35 (P 0x9a67433b3a37) (B 0 86 (P 0x4c493d3a3731) (B 0 60 (B 0 96 (P 0x62605a4b483a39332a) (B 0x715fafa197626036 39 (P 0x4f3b) (P 0x6550))) D)))),(B 0x403e3b37 30 (P 0x6e5f534738) (P 0x4c4738)),(P 0x6e5f5347443e3b),(P 0x4c),(P 0x45413e),(B 0x46453e3a3938 35 D (P 0x4c37)),(B 0xaf604847453e3938 39 (P 0x6c5c3b) (P 0x4d3b)),(B 0x5d52453f3e3c3a383331302c2b 39 (P 0x3b) (P 0x6c))]

theorem checkHp1_m9_11_116 : checkKAll (-9) (118) 11 116 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 116)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_116 = true := by rfl

def hp1Cert_m9_11_119 : List CertTree :=
[(B 0x35292825242220 30 (P 0x4443413b3a39383733322f) (B 0x44 60 (B 0 39 (B 0x4d4a473b38 105 (P 0x483f3a332e2d2a) (B 0xb86c2a 35 (P 0x423d342e) (B 0xbb938d5d 66 (P 0x51) (P 0x68)))) (P 0x625f504d4a3b38)) D)),(B 0x4235332b2a292420 60 (B 0x49c4b0af6c5d 14 (P 0x69605f58484334) (P 0x5f504b433834)) D),(P 0x454442413a39),(B 0x673a3935332b2a292420 60 (B 0x91716c5d4b4238 14 D (P 0x22)) D),(B 0x4a413a39 60 (B 0x714d 14 (P 0x483e) (B 0x3b 35 (P 0x42) (B 0x50 81 (P 0x6f42) (P 0x4542)))) D),(B 0xa067523b3a39383533 59 (P 0x6a40) (P 0x6d)),(B 0x716562605f4d42413a39 14 D (P 0x3b)),(B 0x683935 60 (P 0x424138) D),(B 0x3a393533 60 (B 0x716f6c62605f4d424138 14 D (P 0x31)) D),(P 0x6d67523b3a39383533),(B 0x67533a3935332b2a292420 60 (P 0x424138) D),(B 0x603c3a3935 81 D (B 0x4542 60 (P 0x57) D)),(B 0x3f3533 26 (P 0x4a3c3a39) (B 0xb84a3c3a392e2b 60 (P 0x4d) D)),(B 0xc4352928242220 30 (P 0x44413b3a39383733322f) (B 0x443e 60 (B 0 39 (B 0xaf5c4a473b38 66 (P 0x625f51) (P 0xa4696853)) (P 0x625f504d4a38)) D))]

theorem checkHp1_m9_11_119 : checkKAll (-9) (121) 11 119 (Nat.land 0x900201804304041800108844004800 (rangeMask 11 119)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 119)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 119)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_11_119 = true := by rfl

def hp0Cert_m9_11 : List (List CertTree) := [hp1Cert_m9_11_60,hp1Cert_m9_11_66,hp1Cert_m9_11_74,hp1Cert_m9_11_80,hp1Cert_m9_11_81,hp1Cert_m9_11_86,hp1Cert_m9_11_95,hp1Cert_m9_11_96,hp1Cert_m9_11_105,hp1Cert_m9_11_116,hp1Cert_m9_11_119]

theorem checkHp0_m9_11 : checkHp0Cert (-9) 0x900201804304041800108844004800 11 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [14,26,30,35,39,44,59,60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_11 = true := by
  unfold hp0Cert_m9_11
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_11_119 ?_
  rfl

def hp1Cert_m9_14_60 : List CertTree :=
[(P 0x5e),(P 0x5e)]

theorem checkHp1_m9_14_60 : checkKAll (-9) (65) 14 60 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 60)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_60 = true := by rfl

def hp1Cert_m9_14_66 : List CertTree :=
[(P 0x635d5a575554)]

theorem checkHp1_m9_14_66 : checkKAll (-9) (71) 14 66 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 66)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_66 = true := by rfl

def hp1Cert_m9_14_74 : List CertTree :=
[]

theorem checkHp1_m9_14_74 : checkKAll (-9) (79) 14 74 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 74)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_74 = true := by rfl

def hp1Cert_m9_14_80 : List CertTree :=
[(P 0x5f5755504f4c),(B 0x5552504c4b 26 D (P 0x6a4f))]

theorem checkHp1_m9_14_80 : checkKAll (-9) (85) 14 80 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 80)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_80 = true := by rfl

def hp1Cert_m9_14_81 : List CertTree :=
[(P 0x5b),(P 0x54),(B 0x5e5a57544f 44 D (P 0x69)),(B 0x9a5652 60 (P 0x816c) D),(B 0x54504f47 30 (P 0x6b) (P 0x5b))]

theorem checkHp1_m9_14_81 : checkKAll (-9) (86) 14 81 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 81)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_81 = true := by rfl

def hp1Cert_m9_14_86 : List CertTree :=
[(P 0x52),(P 0x7367645958524c4b4a45),(P 0x595755524e4a),(P 0x5957514c4b4a),(P 0x52),(B 0x554c4b4a484645 60 (P 0x6b5d) D),(P 0x59524c4b4a)]

theorem checkHp1_m9_14_86 : checkKAll (-9) (91) 14 86 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 86)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_86 = true := by rfl

def hp1Cert_m9_14_95 : List CertTree :=
[(P 0x67514f4948),(P 0x554f4c4b484645),(B 0x534b4948 60 D D)]

theorem checkHp1_m9_14_95 : checkKAll (-9) (100) 14 95 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 95)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_95 = true := by rfl

def hp1Cert_m9_14_96 : List CertTree :=
[(P 0xa19d9a67545145),(P 0x73679174605d4845),(B 0x575448464540 60 (P 0x7369604b) D),(P 0x4a4341),(B 0x403d3c3938 30 (B 0xa4a35f53504d47 60 D D) (P 0x5c4fa6a39962534d))]

theorem checkHp1_m9_14_96 : checkKAll (-9) (101) 14 96 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 96)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 96)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_96 = true := by rfl

def hp1Cert_m9_14_105 : List CertTree :=
[(P 0x4b484645),(P 0x4d494847433f),(P 0x736c58514b4948),(P 0x48),(P 0x48),(P 0x48),(B 0x413f3c38 26 (P 0x504d39) (P 0x57494843))]

theorem checkHp1_m9_14_105 : checkKAll (-9) (110) 14 105 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 105)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 105)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 105)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_105 = true := by rfl

def hp1Cert_m9_14_116 : List CertTree :=
[(B 0xb24342403e3b3a31 60 (P 0x918a6c) D),(B 0x474441403e3b 60 D D),(B 0x673c3836312d2c2827 74 (P 0x5e4c48433e3a) (B 0xb2554c 60 (B 0x6c5a3e 39 (P 0x29) (P 0x503b)) D)),(P 0x4b4a48413e3c3b),(B 0x67553c3837362e2d2c2827 60 (P 0x4543403e3b35) D),(B 0x745e453c3836 35 (P 0x46403d37) (P 0xa95ba361554c4937)),(P 0x4543),(B 0x48433e3c3a3836 35 (P 0x4637) (P 0x7f735b4c4937)),(B 0x45433c3b3836 60 (P 0x3e) D),(B 0x67593c3837362e2d2c2827 60 (P 0x4543403e35) D),(B 0x67433c3836312d2c2827 60 (B 0x6c5c3e 39 (P 0x483d3b29) (P 0x5d503b)) D),(B 0xac604847433e3c38 60 (P 0x99836c) D),(P 0x8c6c60573f3c3836343331)]

theorem checkHp1_m9_14_116 : checkKAll (-9) (121) 14 116 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 116)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 116)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 116)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_116 = true := by rfl

def hp1Cert_m9_14_119 : List CertTree :=
[(B 0x383736353431 60 (P 0x6c6b6250) D),(B 0x3c35312e2d29 60 (B 0xac9f916c5d4e 39 (B 0x4d473b38 80 (P 0x46) (B 0x49 66 D (B 0 74 D (B 0 59 (P 0x4c) (B 0 81 (B 0 86 (P 0x40) (B 0 95 D (B 0 96 (P 0x36) (K 0)))) (P 0x45)))))) (P 0x4d49433b38)) D),(B 0x4a473c3b 60 (P 0xa15c56504d) D),(B 0x3c3b38373635 60 (P 0x4f4d41) D),(P 0x9d736d675e433d3c3b38373635),(B 0x604b48433c3b39 39 (P 0x68564738) (P 0x4a38)),(B 0xa6986057483f3c3b363531302e 66 (P 0x54) (P 0x53)),(B 0x3529282725 30 (P 0x9a534644413e3b383736322f) (B 0x443e 105 (P 0x6c605d5751483f3c36302d) (B 0x2d 60 (B 0xb86c 39 (P 0x4d48473b38) (P 0x625c504d4a38)) D)))]

theorem checkHp1_m9_14_119 : checkKAll (-9) (124) 14 119 (Nat.land 0x900201804304041800108844004800 (rangeMask 14 119)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_14_119 = true := by rfl

def hp0Cert_m9_14 : List (List CertTree) := [hp1Cert_m9_14_60,hp1Cert_m9_14_66,hp1Cert_m9_14_74,hp1Cert_m9_14_80,hp1Cert_m9_14_81,hp1Cert_m9_14_86,hp1Cert_m9_14_95,hp1Cert_m9_14_96,hp1Cert_m9_14_105,hp1Cert_m9_14_116,hp1Cert_m9_14_119]

theorem checkHp0_m9_14 : checkHp0Cert (-9) 0x900201804304041800108844004800 14 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [26,30,35,39,44,59,60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_14 = true := by
  unfold hp0Cert_m9_14
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_14_119 ?_
  rfl

def hp1Cert_m9_26_60 : List CertTree :=
[(P 0x575551),(P 0x6d6b63625d5b5a5854),(B 0x88736c69635e5c53514b4948 39 (P 0x55) (B 0x6d5d 30 (P 0x46) (B 0 44 (P 0x52) (X 0 LeafCert.inExtraK0))))]

theorem checkHp1_m9_26_60 : checkKAll (-9) (77) 26 60 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 60)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_60 = true := by rfl

def hp1Cert_m9_26_66 : List CertTree :=
[(P 0x5f5c41),(P 0x605e)]

theorem checkHp1_m9_26_66 : checkKAll (-9) (83) 26 66 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 66)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_66 = true := by rfl

def hp1Cert_m9_26_74 : List CertTree :=
[(P 0x726d6961605e5d5c56514f4d4b4844),(B 0x625756524d454443 60 D D)]

theorem checkHp1_m9_26_74 : checkKAll (-9) (91) 26 74 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 74)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_74 = true := by rfl

def hp1Cert_m9_26_80 : List CertTree :=
[(B 0x857473665754525147463e 60 (P 0x56483f) D),(P 0x716c6b645e5d58565451504c484746),(B 0x7267665f5c57535047423e3c 60 D D),(B 0x8e67625f58514c4948473e3d3a3937 66 (P 0x3c) (B 0x6486725e 44 (P 0x40) (P 0x61)))]

theorem checkHp1_m9_26_80 : checkKAll (-9) (97) 26 80 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 80)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_80 = true := by rfl

def hp1Cert_m9_26_81 : List CertTree :=
[(P 0x5b5a32),(P 0x4d4b4a43),(B 0x6663626158575146 60 (P 0x55) D),(P 0x5552514f4b),(B 0x9a56514b4644433d 66 (P 0x42) (B 0x636257 59 D (B 0x5b54 39 (P 0x40) (B 0 60 (P 0x55) D)))),(B 0x51473e3634332d 60 (B 0x73ac8a6c504b3f 39 (P 0x555440) (P 0x5d5856)) D)]

theorem checkHp1_m9_26_81 : checkKAll (-9) (98) 26 81 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 81)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_81 = true := by rfl

def hp1Cert_m9_26_86 : List CertTree :=
[(B 0x59585552514a4341 60 (P 0x5a5048) D),(P 0x504a),(B 0x725957565554524a4643 60 D D),(B 0x735952514a464341 60 (B 0x7148 39 (P 0x3b) (P 0x50)) D),(P 0x676459585655514f4a4948),(B 0x59514b4a434138 60 (B 0x6c 39 (P 0x503b) (P 0x5d585450)) D)]

theorem checkHp1_m9_26_86 : checkKAll (-9) (103) 26 86 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 86)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_86 = true := by rfl

def hp1Cert_m9_26_95 : List CertTree :=
[(P 0x8a635453514d4948464342),(B 0x6758555452514d4b49483a3837332f 59 (P 0x5b3d) (P 0x736d66635b4340)),(B 0x6a67635e5b51504d49484643 60 (X 0x41 LeafCert.inExtraK0) D),(P 0x625f5c51504f4c4948464342),(P 0x444342413c3a),(P 0x55525150),(B 0x5855514d4c4948463d3a393837332f 60 (P 0x64625f504241) D),(B 0x74555453514d484643413a3837332f2d 60 (P 0x5d) D)]

theorem checkHp1_m9_26_95 : checkKAll (-9) (112) 26 95 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 95)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_95 = true := by rfl

def hp1Cert_m9_26_96 : List CertTree :=
[(P 0x5f53514f4140),(P 0x635a5854514b49484342),(P 0x5351),(P 0x5654),(P 0x5451),(B 0x5f585451504c 60 (P 0x5d) D),(B 0x5b5754514b49484543 60 (P 0x837271) D),(P 0x6059585452514c4a45),(B 0x5451454342403c 60 (P 0x6c5d) D)]

theorem checkHp1_m9_26_96 : checkKAll (-9) (113) 26 96 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 96)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 96)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 96)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_96 = true := by rfl

def hp1Cert_m9_26_105 : List CertTree :=
[(P 0x675d5c58534d4948474342403f3c3a39),(P 0x4d49484342),(P 0x524b49484342),(P 0x6f6b645d5855504b49484643403f3a39),(P 0x453f3a39),(P 0x6c66625d58574c4b49484746403f393330),(B 0x6f6c665d58574948403f3a3330 60 (P 0x55504b4237) D),(P 0x59564f4948),(P 0x6e6c5d585349483f3a3938333025)]

theorem checkHp1_m9_26_105 : checkKAll (-9) (122) 26 105 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 105)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 105)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 105)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_105 = true := by rfl

def hp1Cert_m9_26_116 : List CertTree :=
[(P 0x5f474442403e3d3b3a39),(B 0x474642403e38332e2c2b2a 60 (P 0x5635) D),(P 0x5b5554524c474642403e3a3938),(P 0x6d5e595852474642403e3a393833),(B 0x675550474642403e3a393833312e2c2a 60 (P 0x35) D)]

theorem checkHp1_m9_26_116 : checkKAll (-9) (133) 26 116 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 116)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_116 = true := by rfl

def hp1Cert_m9_26_119 : List CertTree :=
[(P 0x544a47444341403d3b3a39),(B 0x4c4a444342413d 66 D (P 0x6b56)),(B 0x4443423d3b3a3938353433 60 (P 0x4f41) D),(P 0x61444342),(P 0x6d444342),(P 0x4a4443),(B 0xb543423e3d3a39373533 30 (P 0x4132) (B 0x4c4438 60 (P 0x69625f) D))]

theorem checkHp1_m9_26_119 : checkKAll (-9) (136) 26 119 (Nat.land 0x900201804304041800108844004800 (rangeMask 26 119)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 119)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 119)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_26_119 = true := by rfl

def hp0Cert_m9_26 : List (List CertTree) := [hp1Cert_m9_26_60,hp1Cert_m9_26_66,hp1Cert_m9_26_74,hp1Cert_m9_26_80,hp1Cert_m9_26_81,hp1Cert_m9_26_86,hp1Cert_m9_26_95,hp1Cert_m9_26_96,hp1Cert_m9_26_105,hp1Cert_m9_26_116,hp1Cert_m9_26_119]

theorem checkHp0_m9_26 : checkHp0Cert (-9) 0x900201804304041800108844004800 26 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [30,35,39,44,59,60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_26 = true := by
  unfold hp0Cert_m9_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_26_119 ?_
  rfl

def hp1Cert_m9_30_74 : List CertTree :=
[(B 0x625e585655524f 44 (P 0x695b) D)]

theorem checkHp1_m9_30_74 : checkKAll (-9) (95) 30 74 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 74)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 74)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 74)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_74 = true := by rfl

def hp1Cert_m9_30_80 : List CertTree :=
[(B 0x87726b685e5c5853525049464341403d3a3837 60 (P 0x55) D)]

theorem checkHp1_m9_30_80 : checkKAll (-9) (101) 30 80 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 80)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 80)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 80)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_80 = true := by rfl

def hp1Cert_m9_30_81 : List CertTree :=
[]

theorem checkHp1_m9_30_81 : checkKAll (-9) (102) 30 81 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 81)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (peelOutside (102) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_81 = true := by rfl

def hp1Cert_m9_30_86 : List CertTree :=
[(P 0xac74716e696865625f59565553524a47463e3a373432),(P 0x6e6c6b65625f5c5956534d4a44433d37)]

theorem checkHp1_m9_30_86 : checkKAll (-9) (107) 30 86 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 86)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 86)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 86)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_86 = true := by rfl

def hp1Cert_m9_30_95 : List CertTree :=
[(P 0x625a585352514d4c4b4947),(P 0x5b),(P 0x5c56535251504d4746413e3d),(B 0x6e53504d44413d37 60 (P 0x87736b64605c58554948) D)]

theorem checkHp1_m9_30_95 : checkKAll (-9) (116) 30 95 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 95)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 95)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 95)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_95 = true := by rfl

def hp1Cert_m9_30_96 : List CertTree :=
[(B 0x54534f 60 D D)]

theorem checkHp1_m9_30_96 : checkKAll (-9) (117) 30 96 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 96)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_96 = true := by rfl

def hp1Cert_m9_30_105 : List CertTree :=
[(P 0x625d58534d4c4b49474443423f3e3d),(P 0x5d4d4c4b494746444342)]

theorem checkHp1_m9_30_105 : checkKAll (-9) (126) 30 105 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 105)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (peelOutside (126) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_105 = true := by rfl

def hp1Cert_m9_30_116 : List CertTree :=
[(P 0x4c4241403e),(B 0x635447 60 D D)]

theorem checkHp1_m9_30_116 : checkKAll (-9) (137) 30 116 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 116)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 116)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 116)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_116 = true := by rfl

def hp1Cert_m9_30_119 : List CertTree :=
[(P 0x534a4947444342413e),(P 0x4a47),(P 0x4d4a4744),(P 0x534d4a474644413e),(P 0x4a47),(B 0x4d4a474441403e3b3837353432 60 (B 0x6c56 35 (P 0x4f42) (P 0x493d)) D)]

theorem checkHp1_m9_30_119 : checkKAll (-9) (140) 30 119 (Nat.land 0x900201804304041800108844004800 (rangeMask 30 119)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 119)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 119)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_30_119 = true := by rfl

def hp0Cert_m9_30 : List (List CertTree) := [hp1Cert_m9_30_74,hp1Cert_m9_30_80,hp1Cert_m9_30_81,hp1Cert_m9_30_86,hp1Cert_m9_30_95,hp1Cert_m9_30_96,hp1Cert_m9_30_105,hp1Cert_m9_30_116,hp1Cert_m9_30_119]

theorem checkHp0_m9_30 : checkHp0Cert (-9) 0x900201804304041800108844004800 30 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [35,39,44,59,60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_30 = true := by
  unfold hp0Cert_m9_30
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_30_119 ?_
  rfl

def hp1Cert_m9_35_60 : List CertTree :=
[(P 0x65644a4948),(P 0x8f8e7473676564635f5d5c5352514e4c4b4948)]

theorem checkHp1_m9_35_60 : checkKAll (-9) (86) 35 60 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 60)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_60 = true := by rfl

def hp1Cert_m9_35_66 : List CertTree :=
[(P 0x4a),(P 0x74736968666563625e5d585755524e4c4b484645)]

theorem checkHp1_m9_35_66 : checkKAll (-9) (92) 35 66 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 66)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 66)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 66)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_66 = true := by rfl

def hp1Cert_m9_35_74 : List CertTree :=
[(P 0x6c6968675e5d5856514f4d4b4644),(P 0x534f4b464544403d)]

theorem checkHp1_m9_35_74 : checkKAll (-9) (100) 35 74 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 74)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_74 = true := by rfl

def hp1Cert_m9_35_80 : List CertTree :=
[(P 0x605d),(B 0x6f6c5f5d5a5855525150 59 (P 0x5b) (X 0 (LeafCert.neither [14,29] [] [14,29] [[(14,1),(39,1),(47,1),(59,1),(72,1),(92,1)],[(29,1),(32,1),(54,1),(57,1),(74,1),(77,1)]] 0x100025000a40808120004000 1 []))),(P 0x5352504b474645),(B 0x6762605d585149474642403e3d3c 60 (P 0x645b5a504b) D)]

theorem checkHp1_m9_35_80 : checkKAll (-9) (106) 35 80 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 80)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_80 = true := by rfl

def hp1Cert_m9_35_81 : List CertTree :=
[(P 0x3b39),(P 0x65625d5b5a5857565452514f4c),(P 0x6b696766605a58575446453d3c),(P 0x8d6c63605f5854514746453e3d3c3936)]

theorem checkHp1_m9_35_81 : checkKAll (-9) (107) 35 81 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 81)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_81 = true := by rfl

def hp1Cert_m9_35_86 : List CertTree :=
[(B 0x648f8d6f676560595651504b494743423c 59 (P 0x6a) (P 0x4f)),(B 0x7473726a645e595652514f4c4b4a49 60 (X 0x41 LeafCert.inExtraK0) D),(X 0x6b5c5a59585552514f4d4c4b4a494342 LeafCert.inExtraK0),(P 0x47),(B 0x74726859585652514a383733 60 (B 0x736f67655d4d413e 66 (P 0x473c) (B 0x3c 59 (X 0x40 LeafCert.inExtraK0) (X 0x40 LeafCert.inExtraK0))) D),(B 0x7387746d6459585652514b4a4638373331 60 (P 0xa1674e41) D),(P 0x8c877169858473726f635a595655544a45413c38373634332e2d)]

theorem checkHp1_m9_35_86 : checkKAll (-9) (112) 35 86 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 86)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_86 = true := by rfl

def hp1Cert_m9_35_95 : List CertTree :=
[(P 0x605d5553525150),(P 0x6a5e535251504f4d4c4b49464341403d3a),(B 0x74716b65625f5a58535251504c4b49484643413a 66 (P 0x45) (K 0)),(B 0x625553514d46433c 59 (P 0x4f403d) (P 0x5e5d5b4f49413d)),(B 0x585352514d3c38332f2e 60 (B 0x6f67625f5d5a4b4942413a35 59 D (B 0 66 (P 0x45) (B 0 74 D (K 0)))) D),(B 0xa655545351504d4a4645413c383736332f2d 60 (P 0x3e) D)]

theorem checkHp1_m9_35_95 : checkKAll (-9) (121) 35 95 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 95)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_95 = true := by rfl

def hp1Cert_m9_35_96 : List CertTree :=
[(B 0x936054504b4a474645413736 60 (P 0x5d52514e4d) D),(P 0x7f73726f6d6964635d52514c4b46454039),(P 0x746c6b646256545251504f4e4c4b464543424039),(P 0x78737267605d5852514b46454039),(P 0x3e3a39),(B 0x886f6354524c4b46453d 60 (P 0x504e43) D),(B 0x6760594a382a 60 (B 0x64978b746d6c5d51504e41 80 (P 0x2e) (B 0x736f4b 66 D (B 0 81 D (B 0 59 (B 0x36 74 (X 0x34 LeafCert.inExtraK0) (X 0x34 LeafCert.inExtraK0)) (B 0x36 74 (X 0x34 LeafCert.inExtraK0) (X 0x34 LeafCert.inExtraK0)))))) D),(B 0x746766605d58535251494840392f2b2a28272524 60 (P 0x504238) D)]

theorem checkHp1_m9_35_96 : checkKAll (-9) (122) 35 96 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 96)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_96 = true := by rfl

def hp1Cert_m9_35_105 : List CertTree :=
[(P 0x5d5756514f4d4b4a4947),(P 0x53514f4b494643423f),(P 0x6c6b66625f58575150494643423f3e3c),(P 0x61454443423f),(P 0x454443423f),(P 0x53514f4b494643423f),(P 0x6e6c6b67625d5c585753514d4943423f3c302f2e2d)]

theorem checkHp1_m9_35_105 : checkKAll (-9) (131) 35 105 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 105)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_105 = true := by rfl

def hp1Cert_m9_35_116 : List CertTree :=
[(P 0x6051a7a39e9a995d4a47403e3d3c3b),(B 0x5a554b474642 60 (P 0x3e) D),(P 0x5a55504d4b47464240),(P 0x4d),(P 0x6c57514b49474643)]

theorem checkHp1_m9_35_116 : checkKAll (-9) (142) 35 116 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 116)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_116 = true := by rfl

def hp1Cert_m9_35_119 : List CertTree :=
[(B 0x4a49474443413d3c3b 96 (P 0x4b4642) (P 0x5d4b)),(B 0x615d5b4f4a494443423d3c3b 60 (P 0x38) D),(P 0x5d5c564f4a494443423d3c3b),(P 0x73615d5b4f4a494443423d3c3b),(B 0x57514b4a49464443 60 (P 0x4d) D),(B 0x9f5d52494443403e3d3c 74 (B 0 60 (P 0x4d) D) (P 0x5e))]

theorem checkHp1_m9_35_119 : checkKAll (-9) (145) 35 119 (Nat.land 0x900201804304041800108844004800 (rangeMask 35 119)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_35_119 = true := by rfl

def hp0Cert_m9_35 : List (List CertTree) := [hp1Cert_m9_35_60,hp1Cert_m9_35_66,hp1Cert_m9_35_74,hp1Cert_m9_35_80,hp1Cert_m9_35_81,hp1Cert_m9_35_86,hp1Cert_m9_35_95,hp1Cert_m9_35_96,hp1Cert_m9_35_105,hp1Cert_m9_35_116,hp1Cert_m9_35_119]

theorem checkHp0_m9_35 : checkHp0Cert (-9) 0x900201804304041800108844004800 35 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [39,44,59,60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_35 = true := by
  unfold hp0Cert_m9_35
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_35_119 ?_
  rfl

def hp0Cert_m9_39 : List (List CertTree) :=
[[],[(B 0x6b6862615f5c524c4a4641403e3d3b3a3837 59 (P 0x54) (P 0x98716c584f))],[],[(P 0x67635a595655545047464540),(P 0x6d6c6564605d5c5956504f4d4746),(P 0x5e5c595655),(B 0x524caca3746559564d3e3b3837 60 (P 0x4e43) D),(P 0x4240)],[(P 0x5c5a56),(P 0x5a565553504f4d),(P 0x6b64605653504f4d4a49)],[(P 0x6c69665a5554504f4b4a484746413b3936),(P 0x5d5c5a59565554504f4b484746453c3b39),(P 0x605c5b5652)],[(P 0x5c5752514f4d),(P 0x575251)],[(P 0x94664d4c4a474541),(P 0x7169635a),(B 0x504d4a47413e3b38 86 (P 0x595551) (B 0x625c5540 66 (P 0x523d) (B 0x6b56 59 D (B 0 74 (B 0 81 (P 0x65614c) (P 0x5a45)) (P 0x847a73))))),(P 0x564a47),(P 0x605a),(P 0x6c5852514d4c4b4a47)],[(P 0x955c524a49474544434140),(B 0 96 (P 0x524f) (P 0x74634f)),(B 0x4d4a474441403b38 86 (P 0x665d5c595046) (B 0x5f509d5d5c43 66 (P 0x49) (P 0x565349))),(B 0x58574a4947 66 (P 0x6d68) (P 0x53)),(B 0xa6a06e5c4a4744413e3837353428 44 (P 0x403d) (B 0x523d 66 (P 0x6d6853) (B 0x53 60 (B 0x4d 81 (P 0x72) (P 0x62)) D)))]]

theorem checkHp0_m9_39 : checkHp0Cert (-9) 0x900201804304041800108844004800 39 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [44,59,60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_39 = true := by rfl

def hp1Cert_m9_44_60 : List CertTree :=
[(K 0x6c6b6a696664635d5c57555453524f4e)]

theorem checkHp1_m9_44_60 : checkKAll (-9) (95) 44 60 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 60)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_60 = true := by rfl

def hp1Cert_m9_44_66 : List CertTree :=
[(P 0x88857f72716c6b69686665625e5752514f4e484645)]

theorem checkHp1_m9_44_66 : checkKAll (-9) (101) 44 66 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 66)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 66)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_66 = true := by rfl

def hp1Cert_m9_44_74 : List CertTree :=
[(P 0x716f6b6563615e5d5655544f4e4d),(B 0x696562615e575655534f494846 60 D D)]

theorem checkHp1_m9_44_74 : checkKAll (-9) (109) 44 74 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 74)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_74 = true := by rfl

def hp1Cert_m9_44_80 : List CertTree :=
[(P 0x4c4b494746454340),(P 0x4240),(B 0x69615f5c584440 60 D D),(B 0x9e91876b686760474645403a37 59 (P 0x433d) (P 0x6d69615f5b4f493d))]

theorem checkHp1_m9_44_80 : checkKAll (-9) (115) 44 80 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 80)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 80)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 80)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_80 = true := by rfl

def hp1Cert_m9_44_81 : List CertTree :=
[(P 0x65615c5a57534f494645),(P 0x6a65615f5756),(P 0x65615c5a57534f494645),(B 0x888673685e57564f4d 60 (P 0x55) D),(B 0x5e5752504f4847 60 (P 0x6f636256) D)]

theorem checkHp1_m9_44_81 : checkKAll (-9) (116) 44 81 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 81)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 81)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 81)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_81 = true := by rfl

def hp1Cert_m9_44_86 : List CertTree :=
[(P 0x94938e8d857473726f6d69635e5958524f4a49433c3837),(P 0x87836f6d6c6b6a6564635e5c5a5954504d4b4a484341403d),(B 0x6d55524c45adaca69c8874736867594a4946443a33 60 (P 0x50) D),(B 0x74676560594a3331 60 (P 0x6d6c6b625d5c5a55504e4d4b4138) D),(B 0x67594a4541403c393836 60 (B 0x5e5c503e 59 D (B 0x64 66 D (B 0 74 (P 0x61) (B 0 80 D (X 0 LeafCert.inExtraK0))))) D)]

theorem checkHp1_m9_44_86 : checkKAll (-9) (121) 44 86 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 86)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_86 = true := by rfl

def hp1Cert_m9_44_95 : List CertTree :=
[(B 0xa06d675853525041403c37 60 (B 0x65645c5a4b38 66 (P 0x3e) (B 0x45 74 (P 0x3d) (X 0 (LeafCert.inLossNotExtra [14] [(65,[(-15,-1)])] [65] [[(14,1),(29,1),(30,1),(65,2),(80,1),(81,1),(116,1)]])))) D),(B 0x655352504f4b4941403c3a 59 (P 0x47) (B 0x5c5a544c 66 (P 0x3e) (B 0x5545 74 (P 0x3d) (X 0 (LeafCert.inLossNotExtra [14] [(65,[(-14,-1)])] [65] [[(14,1),(30,1),(65,2),(81,1),(116,1)]]))))),(B 0x7c736764625c585352504d4741403c37 60 (P 0x38) D),(B 0x634a4541403c383736 60 (P 0x6f) D)]

theorem checkHp1_m9_44_95 : checkKAll (-9) (130) 44 95 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 95)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 95)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 95)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_95 = true := by rfl

def hp1Cert_m9_44_96 : List CertTree :=
[(B 0x8474666048424039 60 (B 0x8672645c56 74 (P 0x8e80714d) (B 0x5a9d69534d 80 D (B 0x4b 66 D (K 0)))) D),(B 0x9e736f6b6664605f565452504843403e39 59 D (B 0x5a4c 74 D (B 0x4d 66 D (K 0)))),(P 0x454440),(P 0x454440),(B 0x8474666048424039 60 (B 0x8f806f5c56 66 (P 0x4d) (P 0x6a635453)) D),(P 0x9874736d67605d59524a48393833),(B 0x605352504f484140393433312f2e2a 66 (P 0x6255544d3e) (B 0x5554 60 (B 0x38 80 (P 0x47) (B 0x9e6f 74 (P 0x3d) (B 0 81 D (B 0 59 (X 0x5b4c36 (LeafCert.inLossNotExtra [14] [(65,[(-31,1)])] [65] [[(14,1),(29,1),(30,1),(65,2),(66,1),(80,1),(81,1),(116,1),(117,1)]])) (X 0x5b4c36 (LeafCert.inLossNotExtra [14] [(65,[(-31,1)])] [65] [[(14,1),(30,1),(65,2),(66,1),(81,1),(116,1),(117,1)]])))))) D))]

theorem checkHp1_m9_44_96 : checkKAll (-9) (131) 44 96 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 96)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 96)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 96)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_96 = true := by rfl

def hp1Cert_m9_44_105 : List CertTree :=
[(P 0x6f6966605a5754514f4b494543403f),(P 0x57)]

theorem checkHp1_m9_44_105 : checkKAll (-9) (140) 44 105 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 105)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_105 = true := by rfl

def hp1Cert_m9_44_116 : List CertTree :=
[(B 0x615b554d4c4b474645403e3d3c38 60 (P 0x35) D),(P 0x6c5d5752514d4c)]

theorem checkHp1_m9_44_116 : checkKAll (-9) (151) 44 116 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 116)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_116 = true := by rfl

def hp1Cert_m9_44_119 : List CertTree :=
[(B 0x4c4b4a46454443 60 (P 0x41) D),(B 0x605d52 60 (P 0x4d) D),(B 0x4a4946454443 60 (P 0x4d) D)]

theorem checkHp1_m9_44_119 : checkKAll (-9) (154) 44 119 (Nat.land 0x900201804304041800108844004800 (rangeMask 44 119)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (peelOutside (154) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (-9))))) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) hp1Cert_m9_44_119 = true := by rfl

def hp0Cert_m9_44 : List (List CertTree) := [hp1Cert_m9_44_60,hp1Cert_m9_44_66,hp1Cert_m9_44_74,hp1Cert_m9_44_80,hp1Cert_m9_44_81,hp1Cert_m9_44_86,hp1Cert_m9_44_95,hp1Cert_m9_44_96,hp1Cert_m9_44_105,hp1Cert_m9_44_116,hp1Cert_m9_44_119]

theorem checkHp0_m9_44 : checkHp0Cert (-9) 0x900201804304041800108844004800 44 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [59,60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_44 = true := by
  unfold hp0Cert_m9_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m9_44_119 ?_
  rfl

def hp0Cert_m9_59 : List (List CertTree) :=
[[],[(P 0x68666564636261605f5e5c5756)],[(B 0x84807f7372716c68645f5a5652504f 66 (P 0x53) (K 0x54))],[],[(P 0x6a564d38),(B 0x958b87746f6d686357534f494845444240 60 D D),(P 0x6362615e534f494845444240)],[(B 0x8f8983746d6c676559504a4342 81 (P 0x6f) (P 0x69))],[(B 0x85655e504f494241403d3a 66 (P 0x443e) (B 0x615a534b3e 80 (P 0x47) (B 0x6b55 74 D (B 0x6a5c5b 81 D (K 0)))))],[(B 0x66605248423e3c3938 86 (P 0x6463625c51504a41) (B 0x645c56504f4140 80 (P 0x6f62) (B 0x8f6b 66 (P 0x3d) (B 0x61 81 D (B 0 74 (K 0x5b4c45) (K 0x5b4c45)))))),(P 0x634442),(B 0x71649a87666563605e5248 60 (P 0x5c5b5a4d) D),(P 0x69666563605e5a545248)],[(P 0x5c)],[(P 0x635a56555452504f)],[]]

theorem checkHp0_m9_59 : checkHp0Cert (-9) 0x900201804304041800108844004800 59 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [60,66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_59 = true := by rfl

def hp0Cert_m9_60 : List (List CertTree) :=
[[],[(P 0x6362615f5e5453)],[(P 0x6b6362615f5c5851504d4c),(P 0x6b6362615f5e584f4d4c)],[],[(P 0x746a6564625e5c5855504f4d4a4947434140),(P 0x6765645e5c59525150),(P 0x6f6c6b666562605c5b595855504f4d4a4947434140),(P 0x4b4a48424140)],[(B 0x78726b6865625f5c565049474443413e 74 (P 0x6f696352) (P 0x6052)),(P 0x6a4d49),(B 0x78736f6b676462605f5c534b4947 74 D (K 0)),(P 0x4d49)],[(B 0x7269605f5c5652504f4d48 80 (P 0x47) (B 0x715b4b 81 D (K 0))),(P 0x51504843),(B 0x605f504f484341403c39 80 (P 0x47) (B 0x6b645a524b 74 D (B 0x63625c5b5445 66 D (B 0 81 D (K 0)))))],[(P 0x6c5d5b5a5856555251504d),(P 0x625d5c5b5a58575251494642)],[(P 0x5f5c5b565553),(P 0x6564635f5b5a5655504d),(P 0x5f5655),(P 0x5a5653504f4d),(P 0x5a565553504f4d),(P 0x5f5655)],[(P 0x655c56555352504f4d4c4a),(B 0x605f57565553 81 (P 0x724d) (P 0x624d)),(P 0x62615f585655),(P 0x595553),(P 0x66645b555352),(P 0x5f5e5c5a5653),(P 0x5f5956555350)]]

theorem checkHp0_m9_60 : checkHp0Cert (-9) 0x900201804304041800108844004800 60 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [66,74,80,81,86,95,96,105,116,119] hp0Cert_m9_60 = true := by rfl

def hp0Cert_m9_66 : List (List CertTree) :=
[]

theorem checkHp0_m9_66 : checkHp0Cert (-9) 0x900201804304041800108844004800 66 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [74,80,81,86,95,96,105,116,119] hp0Cert_m9_66 = true := by rfl

def hp0Cert_m9_74 : List (List CertTree) :=
[]

theorem checkHp0_m9_74 : checkHp0Cert (-9) 0x900201804304041800108844004800 74 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [80,81,86,95,96,105,116,119] hp0Cert_m9_74 = true := by rfl

def hp0Cert_m9_80 : List (List CertTree) :=
[]

theorem checkHp0_m9_80 : checkHp0Cert (-9) 0x900201804304041800108844004800 80 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [81,86,95,96,105,116,119] hp0Cert_m9_80 = true := by rfl

def hp0Cert_m9_81 : List (List CertTree) :=
[]

theorem checkHp0_m9_81 : checkHp0Cert (-9) 0x900201804304041800108844004800 81 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [86,95,96,105,116,119] hp0Cert_m9_81 = true := by rfl

def hp0Cert_m9_86 : List (List CertTree) :=
[]

theorem checkHp0_m9_86 : checkHp0Cert (-9) 0x900201804304041800108844004800 86 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [95,96,105,116,119] hp0Cert_m9_86 = true := by rfl

def hp0Cert_m9_95 : List (List CertTree) :=
[]

theorem checkHp0_m9_95 : checkHp0Cert (-9) 0x900201804304041800108844004800 95 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [96,105,116,119] hp0Cert_m9_95 = true := by rfl

def hp0Cert_m9_96 : List (List CertTree) :=
[]

theorem checkHp0_m9_96 : checkHp0Cert (-9) 0x900201804304041800108844004800 96 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [105,116,119] hp0Cert_m9_96 = true := by rfl

def hp0Cert_m9_105 : List (List CertTree) :=
[]

theorem checkHp0_m9_105 : checkHp0Cert (-9) 0x900201804304041800108844004800 105 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [116,119] hp0Cert_m9_105 = true := by rfl

def hp0Cert_m9_116 : List (List CertTree) :=
[]

theorem checkHp0_m9_116 : checkHp0Cert (-9) 0x900201804304041800108844004800 116 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [119] hp0Cert_m9_116 = true := by rfl

def hp0Cert_m9_119 : List (List CertTree) :=
[]

theorem checkHp0_m9_119 : checkHp0Cert (-9) 0x900201804304041800108844004800 119 (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) [] hp0Cert_m9_119 = true := by rfl

def treeCert_m9 : List (List (List CertTree)) := [hp0Cert_m9_11,hp0Cert_m9_14,hp0Cert_m9_26,hp0Cert_m9_30,hp0Cert_m9_35,hp0Cert_m9_39,hp0Cert_m9_44,hp0Cert_m9_59,hp0Cert_m9_60,hp0Cert_m9_66,hp0Cert_m9_74,hp0Cert_m9_80,hp0Cert_m9_81,hp0Cert_m9_86,hp0Cert_m9_95,hp0Cert_m9_96,hp0Cert_m9_105,hp0Cert_m9_116,hp0Cert_m9_119]

theorem checkTree_m9 : checkForSCert (-9) (inExtraK0 (-9)) (inExtra (-9)) (inLoss (-9)) treeCert_m9 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-9 : Int))) = 0x900201804304041800108844004800 := by rfl
  have hA : (Nat.land 0x900201804304041800108844004800 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x900201804304041800108844004800 = [11,14,26,30,35,39,44,59,60,66,74,80,81,86,95,96,105,116,119] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m9
  refine checkForSCertLoop_cons checkHp0_m9_11 ?_
  refine checkForSCertLoop_cons checkHp0_m9_14 ?_
  refine checkForSCertLoop_cons checkHp0_m9_26 ?_
  refine checkForSCertLoop_cons checkHp0_m9_30 ?_
  refine checkForSCertLoop_cons checkHp0_m9_35 ?_
  refine checkForSCertLoop_cons checkHp0_m9_39 ?_
  refine checkForSCertLoop_cons checkHp0_m9_44 ?_
  refine checkForSCertLoop_cons checkHp0_m9_59 ?_
  refine checkForSCertLoop_cons checkHp0_m9_60 ?_
  refine checkForSCertLoop_cons checkHp0_m9_66 ?_
  refine checkForSCertLoop_cons checkHp0_m9_74 ?_
  refine checkForSCertLoop_cons checkHp0_m9_80 ?_
  refine checkForSCertLoop_cons checkHp0_m9_81 ?_
  refine checkForSCertLoop_cons checkHp0_m9_86 ?_
  refine checkForSCertLoop_cons checkHp0_m9_95 ?_
  refine checkForSCertLoop_cons checkHp0_m9_96 ?_
  refine checkForSCertLoop_cons checkHp0_m9_105 ?_
  refine checkForSCertLoop_cons checkHp0_m9_116 ?_
  refine checkForSCertLoop_cons checkHp0_m9_119 ?_
  rfl

def hp1Cert_m7_9_24 : List CertTree :=
[]

theorem checkHp1_m7_9_24 : checkKAll (-7) (26) 9 24 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (26) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_24 = true := by rfl

def hp1Cert_m7_9_39 : List CertTree :=
[]

theorem checkHp1_m7_9_39 : checkKAll (-7) (41) 9 39 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_39 = true := by rfl

def hp1Cert_m7_9_42 : List CertTree :=
[(P 0x6961),(P 0x6361)]

theorem checkHp1_m7_9_42 : checkKAll (-7) (44) 9 42 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 42)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_42 = true := by rfl

def hp1Cert_m7_9_51 : List CertTree :=
[(P 0x6d64615e)]

theorem checkHp1_m7_9_51 : checkKAll (-7) (53) 9 51 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 51)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_51 = true := by rfl

def hp1Cert_m7_9_54 : List CertTree :=
[(P 0x6a69605e5d5b58),(P 0x6a69605e5d5b58),(P 0x63605e5d)]

theorem checkHp1_m7_9_54 : checkKAll (-7) (56) 9 54 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_54 = true := by rfl

def hp1Cert_m7_9_57 : List CertTree :=
[(P 0x7569675d5b5a58),(P 0x665d5b5a5855),(P 0x665d5b5a55),(P 0x706a6764615e5b58554e4c)]

theorem checkHp1_m7_9_57 : checkKAll (-7) (59) 9 57 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 57)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_57 = true := by rfl

def hp1Cert_m7_9_66 : List CertTree :=
[(P 0x5e5b5855),(P 0x615e5b5755),(P 0x615e5b5755),(P 0x5e5b5855),(P 0x8d735a55)]

theorem checkHp1_m7_9_66 : checkKAll (-7) (68) 9 66 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 66)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_66 = true := by rfl

def hp1Cert_m7_9_72 : List CertTree :=
[(B 0x5b584f 51 (P 0x57) (P 0x6a6764)),(P 0x58),(P 0x645e5b5a58554f4c4b49)]

theorem checkHp1_m7_9_72 : checkKAll (-7) (74) 9 72 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 72)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_72 = true := by rfl

def hp1Cert_m7_9_81 : List CertTree :=
[(B 0x4f4e4c4b4946 57 (P 0x82736c675d51) (B 0x906751 24 D (B 0 66 D (P 0x5e48)))),(P 0x615e58574f4c49484645),(P 0x584f4c),(P 0x615e58574f4c49484645),(B 0x61584f4c4b4946 21 (P 0x5b4e) (P 0x544e))]

theorem checkHp1_m7_9_81 : checkKAll (-7) (83) 9 81 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 81)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_81 = true := by rfl

def hp1Cert_m7_9_84 : List CertTree :=
[(B 0x93644f4e4c494342403f3a 24 D (B 0x5b39 57 (P 0x45) (B 0x51 42 (B 0x60 51 D (P 0x4b)) (P 0x6960)))),(B 0x614f4943403a 66 (B 0xa69f948d70695a48 21 D (B 0 39 D (B 0 42 (B 0 51 (B 0 54 D (B 0 57 (P 0x4e) (K 0))) (P 0x54)) (P 0x66)))) (B 0xa95e4c 21 (B 0x58 57 (B 0x67605b51 42 D (P 0x5a)) (P 0x73)) (B 0x51 57 (P 0x82736058) (B 0x45 42 (P 0x945a) (B 0 51 (P 0x57544b) (B 0x5b54 39 (B 0 54 (X 0 (LeafCert.neitherK0 [(51,[(-49,-3),(-34,-1),(-33,-1),(-19,2)]),(35,[(-49,2),(-19,-1)]),(5,[(-49,1)]),(21,[(-34,-1)])])) (K 0x756648)) (B 0 54 (X 0 LeafCert.inExtraK0) (P 0x665857)))))))),(P 0x57514f4c49),(P 0x57514f4c49),(P 0x5a554f4e4c),(P 0x7f73705e5a574f4948),(B 0xa99373644f4e4c4943403f3a 51 (P 0x6c69) (P 0x69)),(B 0x614f4c4943403d3a39 72 (P 0x5e5d4b) (B 0x4b 39 (P 0x675e5b58) (B 0 54 (P 0x665e5b58) (B 0 57 (P 0x736c4e) (B 0 21 (P 0x6051) (P 0x675e5b58513f))))))]

theorem checkHp1_m7_9_84 : checkKAll (-7) (86) 9 84 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 84)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_84 = true := by rfl

def hp1Cert_m7_9_87 : List CertTree :=
[(B 0x4c494540 66 (B 0x705b5a554f48 24 D (B 0 39 D (B 0 42 (B 0 51 D (B 0 54 (B 0 57 D (B 0 72 D (K 0))) (P 0x54))) (P 0x69)))) (P 0x756764585548)),(P 0x554e4c49),(B 0x614f4c4b4946403c3a 72 D (P 0x645e5b58554e)),(B 0x4c49 81 (P 0x615b5a4f4b) (B 0x4f48 66 (P 0x695e5a) (B 0x5e 21 (B 0x51 24 (B 0 39 D (B 0 42 D (B 0 51 D (B 0 54 D (B 0 57 D (B 0 72 (K 0) (P 0x54))))))) (P 0x57)) (P 0x5551))))]

theorem checkHp1_m7_9_87 : checkKAll (-7) (89) 9 87 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 87)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_87 = true := by rfl

def t_m7_9_99_0 : CertTree := (B 0x4e49403f3d3a343331302e2b 54 (P 0x6967645b58554f4c) (B 0 66 (P 0xa390676458554f4c) (B 0 42 (P 0x4c45423c) (B 0x55 81 (P 0x4b46422d) (B 0 72 (B 0x9a93735d42 24 (B 0 84 (P 0x5b) (P 0x43)) (P 0x4f)) (B 0x42 24 (P 0x58514f) (B 0 84 (P 0x66645b4c43362a) (B 0x362a 39 (B 0x9f936a6452 57 (B 0 51 (P 0x45) (P 0x4b)) (P 0x51)) (B 0x9f5839 51 (P 0x6a57) (B 0xa66a 57 (P 0x5e) (P 0x64)))))))))))
theorem ct_m7_9_99_0 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 21 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_9_99_0 = true := by rfl
def t_m7_9_99_1 : CertTree := (B 0xab433a34312e2b 81 (B 0xa39c615a4b3d3936 42 (B 0x7069 66 (B 0x5745 21 D (B 0 39 D (B 0 51 D (B 0 54 D (B 0 57 (P 0x4e) (B 0 72 D (K 0))))))) (P 0x9f5e57)) (P 0x7f7069)) (B 0x614f3d 21 (B 0x5e5b4c494233 72 (B 0 39 (P 0x75675839) (B 0x58b267 42 D (B 0 51 D (B 0 57 D (P 0x45))))) (P 0x7367936436)) (B 0 72 (P 0x5d5b514c493f3633) (B 0x36 39 (B 0x5eb8494239 54 (P 0x6d67665848) (B 0x5748 51 (P 0x665b4c) (B 0 57 (P 0x665b4c) (B 0xa6756f 42 D (B 0x5b 66 D (X 0 LeafCert.inExtraK0)))))) (B 0xb85e42 54 (B 0x51 57 (B 0x574948 51 D (P 0x55)) (B 0 42 (P 0x675a5839) (B 0 51 (P 0x55494845) (B 0 66 (P 0x49483c39) (X 0 (LeafCert.neither [51,66] [(50,[(-49,1)]),(35,[(-64,1),(-48,-1),(-34,-1)]),(5,[(-64,1)]),(21,[(-48,1)])] [51,66] [[(5,1),(35,-1),(50,1),(51,1),(81,-1),(96,1)],[(5,1),(21,1),(50,1),(65,-1),(66,1),(80,1),(81,-1),(96,1)]] 0 1 [(-64,1),(-49,-1),(-48,-2),(-34,-2)])))))) (P 0x584cb2a3a2675751))))))
theorem ct_m7_9_99_1 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 24 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_9_99_1 = true := by rfl
def t_m7_9_99_2 : CertTree := (B 0x4fab52 21 (P 0x644c493a) (B 0 42 (P 0x5a) (B 0 66 (P 0x3c) (B 0x4c 51 (P 0x58a294736a64) (B 0 57 (P 0x45) (B 0x63 24 (B 0x6051423a 54 (X 0 (LeafCert.neither [51] [(66,[(-64,-1),(-49,1),(-34,-1)]),(50,[(-49,1),(-19,-1)]),(35,[(-49,1)]),(5,[(-64,-1)]),(21,[(-48,-1)])] [51] [[(5,1),(21,1),(35,1),(51,1),(80,1),(96,1)]] 0x1000100000008000800200020 1 [(-64,-1),(-49,1)])) (P 0x94937566)) (B 0x67605751423a 54 (P 0x584948) (P 0x584948))))))))
theorem ct_m7_9_99_2 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 39 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_9_99_2 = true := by rfl
def t_m7_9_99_3 : CertTree := (B 0x9f706648 24 (P 0x8e816d6c) (P 0x8e816d6c))
theorem ct_m7_9_99_3 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 42 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_9_99_3 = true := by rfl
def t_m7_9_99_4 : CertTree := (P 0x4b49)
theorem ct_m7_9_99_4 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 51 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_9_99_4 = true := by rfl
def t_m7_9_99_5 : CertTree := (P 0x4b49)
theorem ct_m7_9_99_5 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 57 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_9_99_5 = true := by rfl
def t_m7_9_99_6 : CertTree := (B 0x9f706648 24 (P 0x8e816d6c) (P 0x8e816d6c))
theorem ct_m7_9_99_6 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 66 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_9_99_6 = true := by rfl
def t_m7_9_99_7 : CertTree := (B 0x49463f3d 21 (P 0x9a5d4f4e4c40) (P 0x9a9373645d4f4c4240))
theorem ct_m7_9_99_7 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 72 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_9_99_7 = true := by rfl
def t_m7_9_99_8 : CertTree := (B 0xa35a4b3d39 21 (P 0x4c46) (B 0x40 72 (P 0x6f5d574645423f) (B 0x9c6146 39 (P 0x4c) (B 0 24 (P 0x4c49423a) (P 0x4c49423a)))))
theorem ct_m7_9_99_8 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 81 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_9_99_8 = true := by rfl
def t_m7_9_99_9 : CertTree := (B 0xab433a34312b 81 (B 0xa39c615a4b3d3936 42 (B 0x7069 21 D (B 0 39 D (P 0x42))) (P 0x7f7069)) (B 0x614f3d 21 (B 0x5e5b4c494233 72 (B 0 39 (B 0 54 (P 0x675748) (B 0x946648 42 D (B 0 51 D (B 0 57 D (P 0x45))))) (P 0x75675839)) (P 0x7367936436)) (B 0 72 (P 0x5d5b514c493f3633) (B 0x36 39 (B 0x42 54 (B 0x51 51 (P 0x665e585749) (B 0 57 (P 0x5a5857554e49) (B 0 42 (B 0x5b58574b39 66 (P 0x54) (P 0x45)) (B 0 66 (P 0x4948453c39) (X 0 (LeafCert.neitherK0 [(66,[(-64,1),(-48,-1),(-33,1),(-18,1)]),(51,[(-48,1),(-34,1)]),(50,[(-64,-1),(-49,1)]),(35,[(-48,1),(-33,-1)]),(5,[(-49,-1)]),(21,[(-48,-1)]),(14,[(-27,1),(-25,1)]),(44,[(-70,-1)])])))))) (B 0x8d6051 57 (B 0x544845b25849 51 D (P 0x55)) (B 0 51 (P 0x695b58575549) (B 0x45 42 (P 0x5b5857544b39) (B 0x5b 66 (P 0x49483c39) (X 0 LeafCert.inExtraK0)))))) (B 0xb85e494239 54 (B 0x66585148 57 (P 0x5a) (B 0 51 (P 0x45) (B 0 42 (P 0x4b) (B 0 66 (P 0x3c) (K 0))))) (P 0x675b58575148))))))
theorem ct_m7_9_99_9 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 84 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_9_99_9 = true := by rfl
def t_m7_9_99_10 : CertTree := (B 0xb84e4c49403f3d3a3431302e2b 51 (B 0x5d 72 D (B 0x73 24 D (B 0x4f42 57 (P 0x6a645845) (P 0x696445)))) (P 0x8273649c965d))
theorem ct_m7_9_99_10 : checkOneKTree (-7) (101) 9 99 0x8009201040248048001200200 0x8000000000000000000000200 0x180c325860a4c908964224820 87 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_9_99_10 = true := by rfl
def hp1Cert_m7_9_99 : List CertTree := [t_m7_9_99_0,t_m7_9_99_1,t_m7_9_99_2,t_m7_9_99_3,t_m7_9_99_4,t_m7_9_99_5,t_m7_9_99_6,t_m7_9_99_7,t_m7_9_99_8,t_m7_9_99_9,t_m7_9_99_10]

theorem checkHp1_m7_9_99 : checkKAll (-7) (101) 9 99 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 99)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_99 = true := by
  have hPc : (Nat.land 0x200048009201040248048001200200 (rangeMask 9 99)) = 0x8009201040248048001200200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) = 0x8000000000000000000000200 := by rfl
  have hRem : (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (-7))))) = 0x180c325860a4c908964224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m7_9_99
  refine checkKAll_of_dirs (cs1 := [t_m7_9_99_5,t_m7_9_99_6,t_m7_9_99_7,t_m7_9_99_8,t_m7_9_99_9,t_m7_9_99_10]) (aBits := [21,24,39,42,51]) (bBits := [57,66,72,81,84,87]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m7_9_99_0 ?_; refine checkKDirList_cons_tree ct_m7_9_99_1 ?_; refine checkKDirList_cons_tree ct_m7_9_99_2 ?_; refine checkKDirList_cons_tree ct_m7_9_99_3 ?_; refine checkKDirList_cons_tree ct_m7_9_99_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m7_9_99_5 ?_; refine checkKDirList_cons_tree ct_m7_9_99_6 ?_; refine checkKDirList_cons_tree ct_m7_9_99_7 ?_; refine checkKDirList_cons_tree ct_m7_9_99_8 ?_; refine checkKDirList_cons_tree ct_m7_9_99_9 ?_; refine checkKDirList_cons_tree ct_m7_9_99_10 ?_; rfl

def hp1Cert_m7_9_102 : List CertTree :=
[(B 0x46403d3a3431 87 (B 0x554e 81 (P 0x5a48) (P 0x4f4c4948)) (B 0x553f 24 (B 0xa94e49 81 (B 0x48 39 D (B 0 42 (B 0 84 (P 0x54) (P 0x45)) (P 0x69))) (P 0x4c48)) (B 0x4933 81 (B 0x614f4b39 84 (P 0x454236) (B 0x4c 42 (P 0x5445) (P 0x695a))) (B 0x4f39 39 (P 0x6a64584c) (B 0 42 (P 0x4845) (B 0 51 (P 0x574c) (B 0 72 (P 0x64584e4c) (B 0x644e 54 (B 0x60 57 (B 0 66 (B 0 84 (P 0x36) (K 0)) (P 0x48)) (P 0x51)) (P 0x6a60))))))))),(B 0xa54e 39 D (B 0 72 D (B 0xa25851 84 (B 0x45 42 (P 0x54) (B 0 51 (P 0x5d) (B 0 66 (P 0x6c) (P 0x66)))) (P 0x4c45)))),(P 0x4c4946),(B 0x5246 24 D (P 0x49)),(P 0x4c4946),(P 0x554f4c46403f3a),(B 0xab5546433f3a 24 (P 0x49) (B 0x49 42 D (B 0x5b45 66 (P 0x5a) (P 0x48)))),(B 0x554e 39 D (B 0 72 D (B 0xa25851 42 (B 0x54 51 (P 0x5d) (B 0 84 (P 0x66) (P 0x45))) (P 0x5b54)))),(B 0x3a3936 39 (P 0x91674948423f) (B 0 42 (P 0x9c5248423f) (B 0 66 (P 0x665d48423f) (B 0 81 (P 0x4b4946403d) (B 0x4f4946aeab5a 21 (B 0x9f553f 51 D (B 0 54 D (B 0 57 D (B 0 72 D (B 0 84 (P 0x57) (B 0 24 (B 0 87 (K 0) (P 0x42)) (P 0x48))))))) (P 0x554c3f))))))]

theorem checkHp1_m7_9_102 : checkKAll (-7) (104) 9 102 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 102)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_102 = true := by rfl

def hp1Cert_m7_9_117 : List CertTree :=
[(B 0x4039373431 39 D (B 0 51 D (B 0 87 D (B 0x554e 81 (B 0x48 99 (P 0x36) (B 0 42 (B 0x7069 72 D (B 0 66 (P 0x5d) (B 0 57 (B 0 54 (P 0x60) (B 0 84 (P 0x6f4c45) (P 0x6f4c45))) (P 0x6c)))) (B 0x7069 57 (B 0 84 (B 0x4c45 24 (P 0x54) (B 0 66 (P 0x66) (P 0x57))) (P 0x544c45)) (P 0x6c)))) (P 0x4f48))))),(B 0x40393734312e2b2a272522 51 (P 0x554e3c) (B 0 66 (P 0x645d4b) (B 0 81 (P 0xa3a29c7369615a) (B 0 99 (B 0xc7b1574f483d36 42 (B 0x908d70 54 D (B 0 72 D (B 0 57 (P 0x4e) (B 0 84 (B 0 39 (P 0x42) (B 0 87 D (K 0))) (P 0x33))))) (P 0x6c6645)) (B 0x5e4f3d3624 39 D (B 0 87 D (B 0xb14942 42 (P 0x6a66) (B 0 84 (B 0x45 57 (P 0x54) (P 0x6f)) (P 0x4c45))))))))),(P 0x4f4c403d3a39373431),(B 0x403d393734 81 (P 0x705e574f4836) (B 0x36 39 (P 0x4c3a) (B 0 51 (P 0x3c) (B 0 57 (P 0x4e) (P 0x9f75))))),(P 0x40),(P 0x40),(P 0x49b1705e4f48403d3937),(B 0x403d393734 81 (P 0x8e6d5e574f4836) (B 0x36 39 (P 0x4c3a) (B 0 51 (P 0x3c) (B 0 57 (P 0x4e) (P 0x9f75))))),(P 0x4f4c403d3a39373431),(B 0x403d393734312e2b2a2725 81 (P 0x7f70615a4f48) (B 0x574f4836 39 (P 0x6c5e4c3a) (B 0 87 D (P 0x6c5e4c3a30)))),(B 0x40393734312e2b2a272522 51 (P 0x554e3c) (B 0 66 (P 0x645d4b) (B 0 81 (P 0x48b1a29c7369615a) (B 0 99 (B 0xc7b1574f483d36 42 (B 0x9f8d70 54 D (B 0 72 D (B 0 57 (P 0x4e) (B 0 84 (P 0x33) (P 0x54))))) (P 0x6c6645)) (B 0x5e4f3d3624 39 D (B 0 87 D (B 0xb14942 72 D (B 0 54 (P 0x5451) (B 0 57 (P 0x6360) (P 0x6a63))))))))))]

theorem checkHp1_m7_9_117 : checkKAll (-7) (119) 9 117 (Nat.land 0x200048009201040248048001200200 (rangeMask 9 117)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 117)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_9_117 = true := by rfl

def hp0Cert_m7_9 : List (List CertTree) := [hp1Cert_m7_9_24,hp1Cert_m7_9_39,hp1Cert_m7_9_42,hp1Cert_m7_9_51,hp1Cert_m7_9_54,hp1Cert_m7_9_57,hp1Cert_m7_9_66,hp1Cert_m7_9_72,hp1Cert_m7_9_81,hp1Cert_m7_9_84,hp1Cert_m7_9_87,hp1Cert_m7_9_99,hp1Cert_m7_9_102,hp1Cert_m7_9_117]

theorem checkHp0_m7_9 : checkHp0Cert (-7) 0x200048009201040248048001200200 9 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) [21,24,39,42,51,54,57,66,72,81,84,87,99,102,117] hp0Cert_m7_9 = true := by
  unfold hp0Cert_m7_9
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_9_117 ?_
  rfl

def hp1Cert_m7_21_39 : List CertTree :=
[(P 0x635d5b58)]

theorem checkHp1_m7_21_39 : checkKAll (-7) (53) 21 39 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 39)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_39 = true := by rfl

def hp1Cert_m7_21_42 : List CertTree :=
[(P 0x63605b5a585755),(P 0x63605b5a585755)]

theorem checkHp1_m7_21_42 : checkKAll (-7) (56) 21 42 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 42)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_42 = true := by rfl

def hp1Cert_m7_21_51 : List CertTree :=
[(P 0x6a676664)]

theorem checkHp1_m7_21_51 : checkKAll (-7) (65) 21 51 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 51)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_51 = true := by rfl

def hp1Cert_m7_21_54 : List CertTree :=
[(P 0x827f75706d6a6764615b554e4c),(P 0x756d6a6664615d5b55),(P 0x696761),(P 0x66644b)]

theorem checkHp1_m7_21_54 : checkKAll (-7) (68) 21 54 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 54)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_54 = true := by rfl

def hp1Cert_m7_21_57 : List CertTree :=
[(P 0x64),(P 0x73675e5b5a58),(B 0x67645e584c 24 (P 0x4e) (B 0x6d6a 39 (P 0x5d57) (P 0x636057))),(P 0x64)]

theorem checkHp1_m7_21_57 : checkKAll (-7) (71) 21 57 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 57)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 57)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 57)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_57 = true := by rfl

def hp1Cert_m7_21_66 : List CertTree :=
[(B 0x5b585755 57 (P 0x67645e5a) (B 0x5e5a 39 (P 0x6a) (B 0x67 42 (P 0x6966) (P 0x6a66)))),(P 0x645e5b)]

theorem checkHp1_m7_21_66 : checkKAll (-7) (80) 21 66 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 66)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_66 = true := by rfl

def hp1Cert_m7_21_72 : List CertTree :=
[(B 0x645b5855 66 (B 0x5a5754 57 (P 0x5d) (P 0x675d)) (P 0x675e5754)),(P 0x645b585554514f4e4c),(B 0x8b736d67645b58514f4e4c 42 D D),(B 0x81706d67645e5b58554f42403d 42 (P 0x6f69) D)]

theorem checkHp1_m7_21_72 : checkKAll (-7) (86) 21 72 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 72)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_72 = true := by rfl

def hp1Cert_m7_21_81 : List CertTree :=
[(B 0x615e5b58554f4c4b49 66 D (P 0x6754)),(B 0x58 42 (P 0x5a) D),(P 0x5a57),(P 0x615b5855514f)]

theorem checkHp1_m7_21_81 : checkKAll (-7) (95) 21 81 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 81)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_81 = true := by rfl

def hp1Cert_m7_21_84 : List CertTree :=
[(B 0x5e58554f4c4643403f3d3731302b 51 (P 0x827f75706d6a67645b) (B 0 54 (P 0x6d6a6766645b) (B 0 72 (B 0x644e3633 42 (P 0x84736a665b) (B 0x6751 57 (P 0x6c695b) (P 0x66605b45))) (B 0x7067645b4e483633 42 (B 0x6c51 39 (B 0 57 (P 0x42) (B 0 66 (K 0) (P 0x39))) (P 0x57)) (P 0x6351))))),(B 0xa36a676458554c4643 42 (B 0x6966 24 (P 0x6d5e5b) (P 0x45)) (P 0x7f6d66)),(B 0x58554c46 24 (P 0x48) (P 0x67615b)),(P 0x8d6a6766645b58554e4c46),(P 0x6f6a6766645b58554e4c46),(B 0xa091908475736964584c4643 24 (P 0x7e70) (P 0x8170)),(B 0xa36a676458554c4643 42 (B 0x6966 24 (P 0x6d5e5b) (P 0x45)) (P 0x906d66)),(B 0x64554e4c43 57 (P 0x69605d58) (B 0x735d 24 D (B 0x5145 39 (P 0x5e58) (B 0 66 (P 0x5a5848) (P 0x5e5848))))),(P 0x4ba69067615e58554f4c4846432d2b)]

theorem checkHp1_m7_21_84 : checkKAll (-7) (98) 21 84 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 84)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_84 = true := by rfl

def hp1Cert_m7_21_87 : List CertTree :=
[(B 0x554c494643 72 (P 0x5d) (B 0x644e 81 (P 0x615a575445) (B 0x935e5b48 39 D (P 0x6751)))),(B 0x5552 24 (P 0x5857) (P 0x5857)),(B 0x4e4c4946403d 24 (P 0x6442ac979670675751) (B 0x6d97967f706a51423f 57 (P 0x695a) (B 0x5a 51 D (B 0 54 (P 0x5d) (K 0))))),(P 0x4b4946),(P 0x4b4946),(B 0x4e4946403d 24 (P 0x9a9796949370675b) D),(B 0x554f4c49403d3a 24 (B 0x605d9d5b58423f 39 (B 0 54 (B 0x756457 42 D (B 0 51 D (B 0 57 D (P 0x45)))) (P 0xa3676657)) (P 0x39)) (B 0x584e423f 39 (P 0x39) (B 0x8e6d67 42 (B 0x64 66 (P 0x63) (P 0x3c)) D))),(B 0x46403a3331 24 (B 0x97945a514e4c4b4948 72 (P 0x55) (P 0x5e5d)) (B 0x4c493f 39 (P 0x87756d6a67615e585552) (B 0x57514b39 54 (P 0x676661) (B 0x96906f61 72 D (P 0x644e))))),(B 0x554c494643 81 (P 0x5a57544b4845) (B 0xa6905e48 72 D (P 0x64584e)))]

theorem checkHp1_m7_21_87 : checkKAll (-7) (101) 21 87 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 87)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_87 = true := by rfl

def hp1Cert_m7_21_99 : List CertTree :=
[(B 0x554f4c494643403d3a39373634 42 (P 0x6948) (B 0 54 (P 0x6a645e5b58) (B 0 66 (P 0x6a645e5b58) (B 0 81 (P 0x908d70615748) (B 0 57 (P 0x705e5b5a58) (B 0xac70 87 (B 0x93644e42 39 D (B 0 84 (P 0x45) (P 0x48))) (P 0x645b584e42))))))),(P 0x645e5b58554f4c4946403f3d3a),(P 0x5855524c4946),(P 0x9c5b58554e4c46),(P 0x554e4c49),(P 0x554e4c49),(B 0x938273554c49 51 D (P 0x5b4e45)),(P 0x645e5b58554f4c4946403f3d3a),(B 0x64554946403f3d37 72 (P 0x8273706c5d4e42) (B 0x58 42 (P 0x514e4b453c) (B 0 57 (P 0xa69f907567615a4b) (B 0 51 (B 0x755b4e45 54 (P 0x674f4c) (B 0x9a8b6f 39 D (B 0 66 (P 0x54) (B 0 81 (P 0x39) (P 0x57))))) (B 0x75675b4e45 81 (P 0x5e544c) (B 0 39 (B 0x4c42 54 D (P 0x60)) (B 0x6f4c42 54 (B 0 66 D (P 0x5d)) (P 0x60)))))))),(B 0x554946403f3d3a34 42 (P 0x4b3c) (B 0 72 (B 0x645d4e 39 D (B 0 81 D (P 0x4f4c48))) (B 0x644e 39 (B 0x734f4c 81 (P 0x5e5839) (B 0x935e39 51 (P 0x45) (P 0x57))) (B 0 81 (B 0x935e4f4c39 51 (P 0x6f) (P 0x6a)) (B 0x4f39 66 (B 0x69 57 D (B 0x6751 51 D (B 0xa673 54 (P 0x48) (B 0 84 (P 0x36) (X 0 LeafCert.inExtraK0))))) (P 0x69))))))]

theorem checkHp1_m7_21_99 : checkKAll (-7) (113) 21 99 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 99)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_99 = true := by rfl

def t_m7_21_102_0 : CertTree := (B 0x4f4c494643403d3a39373634 87 (P 0x514e4845) (B 0x553f 51 (P 0x665b58) (B 0 54 (P 0x675e58) (B 0 57 (P 0x8d8475) (B 0 66 (P 0x858473) (B 0 81 (B 0x5e48 39 (P 0x63) (B 0 42 (B 0x6a 72 D (B 0 84 (K 0) (P 0x51))) (P 0x695a))) (P 0x675e585748)))))))
theorem ct_m7_21_102_0 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 24 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_102_0 = true := by rfl
def t_m7_21_102_1 : CertTree := (B 0x554643403d3a373631 24 (B 0x584c4948 54 (P 0x6a605e5b57) (B 0x675e3f 51 (P 0x6a) (B 0 72 (P 0x3c) (B 0x51 66 (B 0 57 (P 0x6a5442) (P 0x544b)) (P 0x6a66))))) (B 0x5e584c4948 54 (P 0x6a605b57) (B 0x673f 51 (P 0x6a) (B 0 72 (P 0x3c) (B 0x51 42 (P 0x816f6d) (B 0 66 (B 0 57 (P 0x6a5442) (P 0x544b)) (P 0x6a66)))))))
theorem ct_m7_21_102_1 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 39 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_102_1 = true := by rfl
def t_m7_21_102_2 : CertTree := (B 0x3a37 24 (P 0x94695a4e483936) (B 0x5a49403d36 39 (P 0x58574c) (B 0x4c 54 (P 0x706f615552) (P 0x67584fa6a5977f70615b3f))))
theorem ct_m7_21_102_2 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 42 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_102_2 = true := by rfl
def t_m7_21_102_3 : CertTree := (B 0xa5555240 51 D (B 0 39 (P 0x4e4c) (P 0x4e4c)))
theorem ct_m7_21_102_3 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 54 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_102_3 = true := by rfl
def t_m7_21_102_4 : CertTree := (B 0x55 42 (P 0x4b46) (P 0x4b46))
theorem ct_m7_21_102_4 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 57 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_102_4 = true := by rfl
def t_m7_21_102_5 : CertTree := (B 0x55 42 (P 0x4b46) (P 0x4b46))
theorem ct_m7_21_102_5 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 66 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_102_5 = true := by rfl
def t_m7_21_102_6 : CertTree := (B 0x403a37 24 (P 0x94695a4e483936) (B 0x5a494836 54 (P 0x5552) (B 0xa59f75615b 39 (P 0x5857) (P 0x7f706d))))
theorem ct_m7_21_102_6 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 81 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_102_6 = true := by rfl
def t_m7_21_102_7 : CertTree := (B 0x554643403d3a3731 24 (B 0x48b5584c4939 54 (P 0x6a605e5b57) (B 0x675e3f 51 (P 0x6a) (B 0 72 (P 0x3c) (B 0x51 57 (B 0x6f 66 (P 0x5442) (P 0x5d4b)) (P 0x8e6f))))) (B 0x5e584c4936 54 (P 0xac756d675b) (B 0x673f 51 (P 0x6a66) (B 0x75 66 (B 0 57 (P 0x549a6a42) (P 0x5d514b)) (P 0x6a946d66)))))
theorem ct_m7_21_102_7 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 84 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_102_7 = true := by rfl
def t_m7_21_102_8 : CertTree := (B 0x3a31 24 (B 0xb5403d39 81 (B 0xa648 42 (B 0x494633 57 (B 0x5a 54 (P 0x6a67544e4c) (P 0x7c75614e)) (P 0x69666496615a)) (B 0x33 54 (P 0x759d90615a) (B 0x61 39 (P 0x58a29c5e55524c) (B 0 84 (P 0x5d5a58514e4c30) (B 0x975a57554c494643 51 D (P 0x6a)))))) (B 0 42 (B 0xa64833 57 (P 0x97967069615a57) (B 0 66 (P 0xa59f9767665a5755) (B 0x54a5916955 54 (P 0x615b4e49) (B 0xa29d7561 39 (P 0x52) (P 0x66))))) (B 0x494633 54 (B 0x906f4e4c 51 (P 0x5d58) (B 0 72 (P 0x6a6455544f) (P 0x645d543c))) (B 0 84 (B 0xac4e4c 39 (P 0x48434230) (B 0x695ba6a3936757 51 (P 0x5d) (B 0 72 D (P 0x3c)))) (B 0x5b3f 39 (P 0x67665e5d57524e4c) (P 0x4f4e4c48434230)))))) (B 0x49403d36 39 (B 0x4c 84 (B 0x30 54 (B 0x67a67566584e 51 (P 0x5a) (P 0x6c6a9060)) (B 0x645b58aca6a59667524e 42 (P 0x54) (B 0 51 (B 0 57 D (B 0 66 D (B 0 72 D (B 0 81 (P 0x33) (X 0 LeafCert.inExtraK0))))) (P 0x5d)))) (B 0x5e5848464330 51 (P 0x635b5755) (B 0 72 (P 0x6a5b5755) (P 0x3c)))) (B 0 84 (B 0x5e584c464330 54 (P 0x6f6a67645b55) (B 0x67 51 (P 0x6a645b55) (B 0x75 72 (P 0x5b554e) (P 0x3c)))) (B 0x4c30 54 (B 0xa6a596756d67524e 51 D (P 0x908b66)) (B 0x5d4e3f 81 (B 0x574845 42 (P 0x6f6966635446) (P 0x6f5b5a5133)) (B 0 42 (B 0xa5975b4533 66 (P 0x574f) (P 0x85826a)) (B 0x4633 66 (B 0x6645 57 (P 0x75695a55) (P 0x6d6a5a5142)) (B 0 57 (B 0x755a966a4542 51 (B 0 72 (K 0) (P 0x4f)) (P 0x5e)) (B 0x5a42 72 (P 0x55514b) (B 0 51 (X 0x63555451 LeafCert.inExtraK0) (P 0x635554513c)))))))))))
theorem ct_m7_21_102_8 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 87 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_102_8 = true := by rfl
def t_m7_21_102_9 : CertTree := (B 0xb546403d3a393734 42 (P 0x615aa6a3a29f9c524b) (B 0 39 (B 0xa69f4f4948 81 (P 0x5e57) (B 0x57 51 D (B 0 54 D (B 0 57 (P 0x69) (B 0 66 D (B 0 84 (P 0x54) (P 0x66))))))) (B 0 81 (B 0xa69f574f4948 51 D (B 0 54 D (B 0 57 (P 0x6f) (P 0x69)))) (B 0x4f48 87 (P 0x5d57554e45423f) (B 0x55493f 84 (P 0x5b584c45) (B 0x4c4542 51 (P 0x8864) (B 0 72 (P 0x584e) (P 0x88644e))))))))
theorem ct_m7_21_102_9 : checkOneKTree (-7) (116) 21 102 0x48009201040248048001200000 0x40000000000000000000200000 0x20110c325860a4c908964020800 99 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_102_9 = true := by rfl
def hp1Cert_m7_21_102 : List CertTree := [t_m7_21_102_0,t_m7_21_102_1,t_m7_21_102_2,t_m7_21_102_3,t_m7_21_102_4,t_m7_21_102_5,t_m7_21_102_6,t_m7_21_102_7,t_m7_21_102_8,t_m7_21_102_9]

theorem checkHp1_m7_21_102 : checkKAll (-7) (116) 21 102 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 102)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_102 = true := by
  have hPc : (Nat.land 0x200048009201040248048001200200 (rangeMask 21 102)) = 0x48009201040248048001200000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) = 0x40000000000000000000200000 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (-7))))) = 0x20110c325860a4c908964020800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m7_21_102
  refine checkKAll_of_dirs (cs1 := [t_m7_21_102_5,t_m7_21_102_6,t_m7_21_102_7,t_m7_21_102_8,t_m7_21_102_9]) (aBits := [24,39,42,51,54,57]) (bBits := [66,72,81,84,87,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m7_21_102_0 ?_; refine checkKDirList_cons_tree ct_m7_21_102_1 ?_; refine checkKDirList_cons_tree ct_m7_21_102_2 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m7_21_102_3 ?_; refine checkKDirList_cons_tree ct_m7_21_102_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m7_21_102_5 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m7_21_102_6 ?_; refine checkKDirList_cons_tree ct_m7_21_102_7 ?_; refine checkKDirList_cons_tree ct_m7_21_102_8 ?_; refine checkKDirList_cons_tree ct_m7_21_102_9 ?_; rfl

def t_m7_21_117_0 : CertTree := (B 0xae484340393736312e2b2a28272422 102 (B 0x462d 51 (P 0x49423f) (B 0 87 (P 0x49423f) (B 0x4e 54 (P 0x423f) (B 0 72 (P 0x493f3a) (B 0 66 (P 0x645d3f3a) (B 0 57 (B 0x3f3a 39 (P 0x6a63) (B 0x63 81 (B 0 42 (B 0 84 (B 0 99 (P 0x42) (K 0)) (P 0x51)) (P 0x69)) (P 0x6c))) (B 0 39 (B 0 84 (P 0x58513f3a) (B 0x58 99 (B 0x514942 42 (P 0x45) (B 0 81 (P 0x54) (K 0))) (P 0x665e5142))) (P 0xaca9a66a)))))))) (B 0x46 54 (P 0x6a5e9f9c5b573a) (B 0 51 (B 0x3a 87 (B 0x58 84 (P 0x634f4c) (P 0x6d5b)) (P 0x4e423f3c)) (B 0 87 (P 0x4e423f3c3a) (B 0 84 (B 0xac584f3a 57 (B 0 81 (B 0x5b 72 (P 0x60) (B 0 66 (P 0x5d4b) (B 0 42 (P 0x6954) (B 0 39 (B 0x6f63 99 (K 0) (P 0x30)) (B 0x6351 99 (P 0x42) (K 0)))))) (P 0x5a57)) (P 0x8175)) (B 0x5bb194583f 72 (B 0x4e 66 (P 0x51) (P 0x4b)) (P 0x6a5e4f4e)))))))
theorem ct_m7_21_117_0 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 24 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_117_0 = true := by rfl
def t_m7_21_117_1 : CertTree := (B 0x494846403d3a39373631 42 (P 0x709f5e58524f4533) (B 0x574f33 84 (P 0x5b4c) D))
theorem ct_m7_21_117_1 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 39 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_117_1 = true := by rfl
def t_m7_21_117_2 : CertTree := (B 0x46403a3736 39 (P 0x6d615e524f453d) (B 0x52453d 51 (P 0x589f9c6155) (B 0 87 (P 0x493c) (B 0x9f9c6155 84 (B 0x54 54 D (P 0x5d)) (P 0x5854)))))
theorem ct_m7_21_117_2 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 42 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_117_2 = true := by rfl
def t_m7_21_117_3 : CertTree := (P 0x46)
theorem ct_m7_21_117_3 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 51 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_117_3 = true := by rfl
def t_m7_21_117_4 : CertTree := (B 0x6f4640 39 (P 0x4c48) D)
theorem ct_m7_21_117_4 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 54 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) false t_m7_21_117_4 = true := by rfl
def t_m7_21_117_5 : CertTree := (B 0x6f4640 39 (P 0x4c48) (B 0x75665748 51 (P 0x6d6a60) (P 0x6d60)))
theorem ct_m7_21_117_5 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 84 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_117_5 = true := by rfl
def t_m7_21_117_6 : CertTree := (P 0x46)
theorem ct_m7_21_117_6 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 87 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_117_6 = true := by rfl
def t_m7_21_117_7 : CertTree := (B 0x494846403d3a39373631 51 (P 0x4e) (B 0 87 (P 0x3c) (B 0x58 54 (P 0x5b4f4c) (B 0 84 (P 0x906d675e4f4c) (B 0x5e4f4c3f 42 (B 0x4533 57 (P 0x54) (B 0 81 (P 0x42) (P 0x57))) (P 0x5b33))))))
theorem ct_m7_21_117_7 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 99 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_117_7 = true := by rfl
def t_m7_21_117_8 : CertTree := (B 0x37 42 (B 0x4b40 51 (P 0xa655463f) (B 0 87 (P 0xa65549463f) (B 0xa655 72 (P 0x514e463f) (B 0 66 (P 0x5d5246) (B 0 57 (B 0x4f4e46 54 (P 0x60) (B 0 81 (B 0 84 (P 0x6f) (B 0 39 (P 0x51) (B 0 99 (P 0x42) (K 0)))) (P 0x54))) (P 0x6a64)))))) (B 0x40 51 (B 0x463f 66 (P 0x55514e) (B 0 72 (P 0x55514e) (B 0 87 (P 0x936c645d544945) (B 0x6c5d544945 57 (P 0x6d6158) (B 0 81 (P 0x4f4b) (B 0x9369 39 D (B 0 99 D (P 0x513d)))))))) (B 0 87 (B 0xa69d96645d49463f 84 (B 0x5b 39 D (B 0 99 D (P 0x3d))) (P 0x6f5b)) (B 0 81 (B 0x5146b1aca68b7061554e 57 D (P 0x4b)) (B 0 57 (P 0x6f5d55544e4b494645) (B 0 66 (P 0x9a8e736c554e46453f) (B 0 72 (P 0x6c675d58555446453f) (B 0x49a59d9673645d54 39 (P 0x4c) (B 0 99 (P 0x42) (B 0x3f3d 54 (B 0x5b 84 D (X 0 LeafCert.inExtraK0)) (P 0x605b)))))))))))
theorem ct_m7_21_117_8 : checkOneKTree (-7) (131) 21 117 0x200048009201040248048001200000 0x200000000000000000000000200000 0x20190c325860a4c908964000000 102 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) true t_m7_21_117_8 = true := by rfl
def hp1Cert_m7_21_117 : List CertTree := [t_m7_21_117_0,t_m7_21_117_1,t_m7_21_117_2,t_m7_21_117_3,t_m7_21_117_4,t_m7_21_117_5,t_m7_21_117_6,t_m7_21_117_7,t_m7_21_117_8]

theorem checkHp1_m7_21_117 : checkKAll (-7) (131) 21 117 (Nat.land 0x200048009201040248048001200200 (rangeMask 21 117)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 117)) (-7))))) (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) hp1Cert_m7_21_117 = true := by
  have hPc : (Nat.land 0x200048009201040248048001200200 (rangeMask 21 117)) = 0x200048009201040248048001200000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 117)) = 0x200000000000000000000000200000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 117)) (-7))))) = 0x20190c325860a4c908964000000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m7_21_117
  refine checkKAll_of_dirs (cs1 := [t_m7_21_117_5,t_m7_21_117_6,t_m7_21_117_7,t_m7_21_117_8]) (aBits := [24,39,42,51,54,57,66]) (bBits := [72,81,84,87,99,102]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m7_21_117_0 ?_; refine checkKDirList_cons_tree ct_m7_21_117_1 ?_; refine checkKDirList_cons_tree ct_m7_21_117_2 ?_; refine checkKDirList_cons_tree ct_m7_21_117_3 ?_; refine checkKDirList_cons_tree ct_m7_21_117_4 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m7_21_117_5 ?_; refine checkKDirList_cons_tree ct_m7_21_117_6 ?_; refine checkKDirList_cons_tree ct_m7_21_117_7 ?_; refine checkKDirList_cons_tree ct_m7_21_117_8 ?_; rfl

def hp0Cert_m7_21 : List (List CertTree) := [hp1Cert_m7_21_39,hp1Cert_m7_21_42,hp1Cert_m7_21_51,hp1Cert_m7_21_54,hp1Cert_m7_21_57,hp1Cert_m7_21_66,hp1Cert_m7_21_72,hp1Cert_m7_21_81,hp1Cert_m7_21_84,hp1Cert_m7_21_87,hp1Cert_m7_21_99,hp1Cert_m7_21_102,hp1Cert_m7_21_117]

theorem checkHp0_m7_21 : checkHp0Cert (-7) 0x200048009201040248048001200200 21 (inExtraK0 (-7)) (inExtra (-7)) (inLoss (-7)) [24,39,42,51,54,57,66,72,81,84,87,99,102,117] hp0Cert_m7_21 = true := by
  unfold hp0Cert_m7_21
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m7_21_117 ?_
  rfl

end Gk04
