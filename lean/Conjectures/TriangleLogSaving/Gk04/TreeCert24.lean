import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m4_9_30 : List CertTree :=
[]

theorem checkHp1_m4_9_30 : checkKAll (-4) (35) 9 30 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 30)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_30 = true := by rfl

def hp1Cert_m4_9_39 : List CertTree :=
[]

theorem checkHp1_m4_9_39 : checkKAll (-4) (44) 9 39 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_39 = true := by rfl

def hp1Cert_m4_9_51 : List CertTree :=
[(P 0x63),(P 0x6661605e5b57),(P 0x6664615e5b57)]

theorem checkHp1_m4_9_51 : checkKAll (-4) (56) 9 51 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 51)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_51 = true := by rfl

def hp1Cert_m4_9_54 : List CertTree :=
[(P 0x76706d6a6764615e5b58524f),(P 0x6664615e5b5752),(P 0x6d64605e58)]

theorem checkHp1_m4_9_54 : checkKAll (-4) (59) 9 54 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_54 = true := by rfl

def hp1Cert_m4_9_81 : List CertTree :=
[(B 0x64554e4c4645433d 21 (P 0x5752514f4842) (P 0x5b52514f494842)),(P 0x706d6a675b57524f4c48464543),(B 0x645d5a524f4c 51 (P 0x7e72) (B 0 39 (B 0x54 54 (P 0x51) (X 0 LeafCert.inExtraK0)) (P 0x5b54)))]

theorem checkHp1_m4_9_81 : checkKAll (-4) (86) 9 81 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 81)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_81 = true := by rfl

def hp1Cert_m4_9_84 : List CertTree :=
[(B 0x73645b524f4e4c49433f3d3a37363431 30 (P 0x67615d3c) (P 0x6c5e5d423c)),(B 0x675e524f4c4b43423f3d373634 30 (B 0x6a5b583c 39 D (B 0 51 (B 0 54 D (X 0 LeafCert.inExtraK0)) (P 0x48))) (P 0x706c6a5b583c)),(P 0x67615e5d5b58524f4c4b43423d),(P 0x5e5b54524f4c4b),(P 0x52514c),(P 0x5e5b54524f4c4b),(B 0x4f4c 15 (P 0x5b5855524e) (P 0x589a5e524b))]

theorem checkHp1_m4_9_84 : checkKAll (-4) (89) 9 84 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 84)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_84 = true := by rfl

def hp1Cert_m4_9_96 : List CertTree :=
[(B 0x4e3734312e 81 (B 0xb15d55463936 39 (B 0x3c 54 (P 0x6a694c) (P 0x6354a9a3a26a69)) (B 0x544c 84 (P 0x5e524543) (B 0 21 (P 0x48454342) (P 0x52514543423a)))) (B 0x3d36 21 (B 0x4f494039 39 (P 0x706c6a645b48) (P 0xa29c6a645b55)) (B 0x4f4039 84 (B 0x9c936d6c5e5849483f 39 (P 0x4b45) (P 0x6a45)) (P 0x645b584c49433a33)))),(B 0x5243403d393734 30 (P 0x4f4c) (P 0x64615ea69f675b584c3c)),(B 0x645d5243403d 39 (P 0x67615a5445) (B 0x76615a4c 21 (P 0x48) (B 0 51 (P 0x88706d) (B 0 54 (X 0x665451 LeafCert.inExtraK0) (P 0x5b5451))))),(P 0x524c4b48),(B 0x46403d3937 21 (P 0x524c4842) (B 0x5748 30 (B 0x43 51 (P 0xa29c938d87766d) (B 0 54 (B 0x76a39c8b726a6651 39 (X 0 LeafCert.inExtraK0) (P 0x45)) (P 0x7067615b5a5851))) (B 0x52433c 39 (B 0x705a4c4b45 51 (B 0 54 (X 0 LeafCert.inExtraK0) (P 0x51)) (B 0 54 (P 0x51) (P 0x60))) (P 0x69a370615a4c45)))),(P 0x6c4f453f3d393734)]

theorem checkHp1_m4_9_96 : checkKAll (-4) (101) 9 96 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 96)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 96)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_96 = true := by rfl

def hp1Cert_m4_9_99 : List CertTree :=
[(P 0x73645d554e433d3a373431302e),(B 0x4943 30 (P 0x6c645d4b) (P 0x524f4c4b)),(P 0x58524f4b494843423d),(P 0x4f4948),(P 0x6f615e584c494643423d),(B 0x43423d37 51 (P 0x766d67646057) (B 0xa59d67 81 (P 0x706f695739) (B 0x574f4c4839 39 (B 0x6d45 30 (P 0x3c) (B 0 54 (X 0 (LeafCert.neitherK0 [(17,[(-27,1),(-22,1)]),(47,[(-67,-1)])])) (P 0x63))) (P 0x6d5e45)))),(B 0x39 15 (P 0x5b5855524f4e4c4943403d3a) (B 0x3d3c 30 (P 0x73645d524c494340) (B 0x4c49aeab9c5d 21 (B 0x9f5842 84 (P 0x45) (P 0x51)) (P 0x584f42))))]

theorem checkHp1_m4_9_99 : checkKAll (-4) (104) 9 99 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 99)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_99 = true := by rfl

def hp1Cert_m4_9_120 : List CertTree :=
[(B 0x43bab4b15d4e3731302e2d282725 21 (P 0x4039362a) (B 0 99 (P 0x4b483c39) (B 0 96 (B 0x4536 81 D (B 0x54 39 (P 0x4b) (P 0x63))) (B 0x4c36 81 (P 0x876a45) (P 0x5b584945))))),(P 0x4b4843423c3a393736),(B 0x6c5d49433d3a3734 96 D (P 0x4c36)),(B 0x553d 30 (P 0x43) (P 0x7f70615b52)),(P 0x4845403c3a),(B 0x6c5d49433d3a3734 51 (P 0x4c) (P 0x48))]

theorem checkHp1_m4_9_120 : checkKAll (-4) (125) 9 120 (Nat.land 0x1000009001200000048008040208200 (rangeMask 9 120)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 120)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 120)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_9_120 = true := by rfl

def hp0Cert_m4_9 : List (List CertTree) := [hp1Cert_m4_9_30,hp1Cert_m4_9_39,hp1Cert_m4_9_51,hp1Cert_m4_9_54,hp1Cert_m4_9_81,hp1Cert_m4_9_84,hp1Cert_m4_9_96,hp1Cert_m4_9_99,hp1Cert_m4_9_120]

theorem checkHp0_m4_9 : checkHp0Cert (-4) 0x1000009001200000048008040208200 9 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [15,21,30,39,51,54,81,84,96,99,120] hp0Cert_m4_9 = true := by
  unfold hp0Cert_m4_9
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_9_120 ?_
  rfl

def hp1Cert_m4_15_21 : List CertTree :=
[]

theorem checkHp1_m4_15_21 : checkKAll (-4) (32) 15 21 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 21)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (peelOutside (32) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_21 = true := by rfl

def hp1Cert_m4_15_30 : List CertTree :=
[]

theorem checkHp1_m4_15_30 : checkKAll (-4) (41) 15 30 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_30 = true := by rfl

def hp1Cert_m4_15_39 : List CertTree :=
[]

theorem checkHp1_m4_15_39 : checkKAll (-4) (50) 15 39 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 39)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_39 = true := by rfl

def hp1Cert_m4_15_51 : List CertTree :=
[(P 0x73706a67645b58)]

theorem checkHp1_m4_15_51 : checkKAll (-4) (62) 15 51 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 51)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_51 = true := by rfl

def hp1Cert_m4_15_54 : List CertTree :=
[(P 0x64),(P 0x69676361),(P 0x69676361),(P 0x67666461)]

theorem checkHp1_m4_15_54 : checkKAll (-4) (65) 15 54 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 54)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_54 = true := by rfl

def hp1Cert_m4_15_81 : List CertTree :=
[(P 0x64575554524f4e4b49),(P 0x706764615b5a5855524f4e4c4943423d),(P 0x6d695a5755524e4946),(P 0x514f4e),(P 0x635d5855544f49)]

theorem checkHp1_m4_15_81 : checkKAll (-4) (92) 15 81 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_81 = true := by rfl

def hp1Cert_m4_15_84 : List CertTree :=
[(P 0x61585754524f4e4c4b49),(B 0x554e4c49484543 39 (P 0x9487706a524b) (B 0x524b 54 (P 0x6967615a) (P 0x76706960))),(B 0x7055524e 51 (P 0x5754) (P 0x5e5b5857)),(P 0x5a55),(P 0x645e58a59c996c5d544e4b4645423f)]

theorem checkHp1_m4_15_84 : checkKAll (-4) (95) 15 84 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 84)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_84 = true := by rfl

def hp1Cert_m4_15_96 : List CertTree :=
[(B 0x4e49403d3c3a 30 (P 0x585552514c4543) (B 0x58524c 39 (P 0xaca9a6554f4b) (B 0x554f 84 (P 0x726d45423f) (P 0x645b4543)))),(P 0x52aca9a65d514e4c4943403d3c3a393736342e2d),(P 0x524cb1a8a36d6c634f4e49433c3a39373634),(P 0x5855524c49484543),(B 0xa3705aaca997734e4c4943403d3c3a393736342e2d 51 (P 0x5b) (P 0x52)),(B 0x4e43403c3a372e2d 39 (P 0x8276736a67645e5b5855524c49b1a84f) (B 0 51 (B 0x57bb6d3f 30 (P 0x49484542) (P 0x76726f6c67665b58524b49)) (B 0xbb9c90886d3f 81 (P 0x63605451484542) (P 0x6a635b483936))))]

theorem checkHp1_m4_15_96 : checkKAll (-4) (107) 15 96 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 96)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_96 = true := by rfl

def hp1Cert_m4_15_99 : List CertTree :=
[(B 0x4e43403d3c3a 81 (P 0x6f57544f4b4845) (B 0x4f45 51 (P 0x97766d49) (P 0x635ea6a5a36d))),(B 0x645e55524f4e4c49433d3a393734 39 (P 0x4b3c) (B 0 54 (P 0x5a58514b) (P 0x67605851))),(P 0x877f70968d6a5e5b4f4e4c49453d3c3a373634),(P 0x524f4e49),(P 0x4f4845),(B 0x5b5752acab5d4f4e49463d3a393634302e 54 (B 0x6a64 30 (P 0x45) (P 0x51)) (P 0x64)),(B 0x645e55524f4e4c49433d3a393734 39 (P 0x4b3c) (B 0 54 (P 0x5a58514b) (P 0x67605851))),(B 0x5d4e3c37 21 (P 0x645e5b5855524f4c4943403d3a) (B 0x5549403a39 39 (P 0x4f4c4b484542) (B 0x4f4c 54 (P 0x615e5a) (P 0x635e))))]

theorem checkHp1_m4_15_99 : checkKAll (-4) (110) 15 99 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 99)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_99 = true := by rfl

def hp1Cert_m4_15_120 : List CertTree :=
[(B 0x4e2e2d282524 30 (B 0xbab446403d393730 51 (P 0x6160524f43) (B 0 84 (P 0x66514f43) (P 0x9f9c6760))) (B 0x3c2a 99 (B 0xbab4b1aeacaba66c5d49393630 51 D (B 0 84 D (P 0x66))) (B 0xab493d30 54 (P 0x97645a55) (B 0xbbb5ac64 84 (P 0x6758573a34) (B 0x9d583aba57 39 (P 0x55) (B 0 96 (B 0 51 (P 0x6d) (P 0x5b)) (P 0x4f40))))))),(B 0xb74e302d282521 99 (B 0xcaa55e4f463d3a39342e 51 (B 0x876d584843 39 (P 0x3c) (B 0 54 D (B 0 81 D (B 0 84 (B 0 96 D (K 0)) (P 0x33))))) (B 0xab6d575248 39 (P 0x5a3c) (P 0x613c))) (B 0x5d24 84 (B 0xac736c4334 51 (P 0x766d6758573a) (B 0xb4b2a56d665e4833 81 (P 0x4b) (P 0x675b))) (B 0 51 (B 0xb4a56d5e574834 54 (P 0xbbacab99726664) (B 0x72 39 (P 0x5452423d3c) (P 0x9366544c))) (B 0x57483a 81 (B 0xba434233 54 (P 0x5245b2a558514b) (P 0xa39d8b726a6658)) (B 0 54 (P 0x51bab2acaba58b726a665833) (B 0xa558 96 (P 0x877661603c3633) (P 0x524bb2ac5143bbba8e7661))))))),(P 0x6c6a635b544f4c484645433c373430),(B 0x9d766d574c4948423f3734 39 (P 0x4b) (P 0xa36f69675b)),(P 0x645d4f4b43),(P 0x96766a5d4f4b43),(P 0xa39d766d6c574c4948423f3734),(B 0xbba36c63544f4c4845433c373430 51 (B 0x52 84 (P 0x3a) (P 0x665b)) (P 0x5752)),(B 0x433d3a393734302e2d2b28 39 (B 0xac55 96 D (P 0x27)) (P 0x615e524faca2675d5855493c))]

theorem checkHp1_m4_15_120 : checkKAll (-4) (131) 15 120 (Nat.land 0x1000009001200000048008040208200 (rangeMask 15 120)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (-4))))) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) hp1Cert_m4_15_120 = true := by rfl

def hp0Cert_m4_15 : List (List CertTree) := [hp1Cert_m4_15_21,hp1Cert_m4_15_30,hp1Cert_m4_15_39,hp1Cert_m4_15_51,hp1Cert_m4_15_54,hp1Cert_m4_15_81,hp1Cert_m4_15_84,hp1Cert_m4_15_96,hp1Cert_m4_15_99,hp1Cert_m4_15_120]

theorem checkHp0_m4_15 : checkHp0Cert (-4) 0x1000009001200000048008040208200 15 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [21,30,39,51,54,81,84,96,99,120] hp0Cert_m4_15 = true := by
  unfold hp0Cert_m4_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m4_15_120 ?_
  rfl

def hp0Cert_m4_21 : List (List CertTree) :=
[[(B 0x766a615e5d5b584f4c494342403d3934 39 (P 0x453c) (P 0x605a3c)),(P 0x6a695e5b57554f4948),(P 0x5b57544b49),(P 0x5b57544b49),(B 0x5b97584f4c4946 30 (P 0x7367615e5d4b) (P 0x6a67615e514b))],[(P 0x736c645d4943),(B 0x676058514c49 39 (P 0x4b) (P 0x524f4b))],[(B 0x5b524f4c494643403d3a3936342e 84 (B 0x5130 51 (B 0x6057 54 D (P 0x6966)) (P 0x605e5857)) (B 0x675e 51 (P 0x3f) (B 0x76706d585148 39 (B 0 81 (P 0x33) (P 0x45)) (P 0x3c)))),(P 0x69615d5b5a4f4c4948464543403d3a393634),(P 0x4e494843),(P 0x5d5b5a574f4c4948464543403d3a393634),(B 0x734c4943403d393634 51 (B 0x675857 54 (P 0x8b726d514f4e) (B 0 39 (B 0x726d6c4f 81 (P 0x54) (P 0x45)) (B 0 81 (P 0x5d544f45) (P 0x706f6d63544f33)))) (B 0xa696673f 54 (P 0x6d5e5b514f) (B 0x9d93767260 39 D (B 0x6d 81 D (P 0x45))))),(B 0x43403d3a3727 30 (P 0x73645e5d524c49463c) (B 0xb5493c 81 (P 0x5a57524c4b) (B 0 39 (B 0x9f615e524c4b 54 D (P 0x6a695a)) (B 0xa69f524b 54 (P 0x706a69615a) (P 0x8b70615a)))))],[(B 0xa5734e403d3a3734302e2d2b 99 (B 0xa65d4f 84 D (B 0x57 51 (P 0x51) (P 0x66))) (P 0x4f48)),(P 0x5855524c494643403d3c3a3734),(P 0x4e4b48423f),(P 0x4b49),(P 0x4845),(B 0xaeab524f4e4c4b493c3a39 54 (P 0x42) (P 0x695b5a)),(P 0x6c5d584f4e4c49423c3a3936)]]

theorem checkHp0_m4_21 : checkHp0Cert (-4) 0x1000009001200000048008040208200 21 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [30,39,51,54,81,84,96,99,120] hp0Cert_m4_21 = true := by rfl

def hp0Cert_m4_30 : List (List CertTree) :=
[[(P 0x857f7673706d6a6764615e5b58524c4946453d3c3a373634),(P 0x63615e5b5854524c49),(P 0x63605e5a5854524c4b49484645),(P 0x615e5d5b58573937)],[(B 0x736c645b5855524f4c4946433d3c342e28 84 (P 0x2a) D),(B 0x73675e58524f4c4946403d3c342e 54 (P 0x7269a66cac76645a) (B 0x64484236 51 (P 0x3f33) (B 0xa96c60574b 81 (P 0x2d) (K 0))))],[(B 0x6455524f4c4946433d 51 (B 0x615e5848 54 D (P 0x76704b)) (P 0x6d67615e585748)),(P 0x676663615e5752514f4c49),(P 0x5e5a5552514f4c),(B 0x5e5b5a57514f4c49 51 D (P 0x5248)),(B 0x9f9c8a736c5d4946 54 (P 0x6f67615a4b) (P 0x766f6961604b)),(B 0x5852a25d4f494846 54 D (P 0x9764))],[(P 0x58a5a255524e46454342403d),(B 0x9c6758494846433d3c3a3734 84 (P 0x695742) (B 0x766d4c42 81 (P 0x45) (P 0x635e))),(P 0x524643),(P 0x766c675d5852494846433d3c3a3734)]]

theorem checkHp0_m4_30 : checkHp0Cert (-4) 0x1000009001200000048008040208200 30 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [39,51,54,81,84,96,99,120] hp0Cert_m4_30 = true := by rfl

def hp0Cert_m4_39 : List (List CertTree) :=
[[(P 0x6c6766615e5b5a5755524f4b484643403f3d3c3a),(K 0x63a99a6d61605e5b5a585552514f4b464342403f3d3c3a),(B 0x615e5b5a58392d 51 (P 0x60) (P 0x6760))],[(B 0x69a28d76705d5a55524f4b4846453d3937 51 (P 0x6042) D),(B 0x8776695d5a55524f4c4b48463d3937 51 (P 0x6042) D),(P 0x6c66615e5b5a5755524f4c4b48463f3d3a3937)],[(B 0x5855524f4c4b46403f3c34 81 (P 0x5a39) (P 0x67615b5a5748)),(B 0x6d605e5b5855524f4c4b494642403c 81 (P 0x39) (K 0x726351)),(P 0x695e5d58575552514f4c494846),(B 0x6a605e5b5855524f4c4b494642403c 81 (P 0x575439) (X 0x61 LeafCert.inExtraK0)),(B 0x55524c4b4939 51 (P 0x5b5a58575451) (P 0x676361605851))],[(P 0x55524e4c49),(P 0x524e4c),(P 0x524e4c),(P 0x5552514e4c49)]]

theorem checkHp0_m4_39 : checkHp0Cert (-4) 0x1000009001200000048008040208200 39 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [51,54,81,84,96,99,120] hp0Cert_m4_39 = true := by rfl

def hp0Cert_m4_51 : List (List CertTree) :=
[[(P 0x64635d5b5a5754524f4c4b4948454342403f3d3a),(P 0x6c6966635d5b58575452514f4c4b494543423f39)],[(P 0x918d6c69645e5b5a5857555249403d3c3a3937),(B 0x7c736c67605e5b5a5754524f4b494540 81 (P 0x42) (K 0))],[(P 0x6966615d5b5a5857524f4c4b403f3d3a3937),(P 0x9390766f6c605d5a585751),(B 0x85766c675d584843 54 (B 0x6d605e5b4f4c 81 (X 0 LeafCert.inExtraK0) (P 0x45)) (B 0 81 (P 0x615b514f45) (K 0x9081726f635b544f))),(P 0x63615e5d3c3a3937)],[(P 0x5e555452514f4e4c403f),(P 0x5a52),(P 0x976f69604e),(P 0x615e5d58524f4e4c49)]]

theorem checkHp0_m4_51 : checkHp0Cert (-4) 0x1000009001200000048008040208200 51 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [54,81,84,96,99,120] hp0Cert_m4_51 = true := by rfl

def hp0Cert_m4_54 : List (List CertTree) :=
[[(P 0x696766646361605e5d58575554514f4c4b48)],[(P 0x8e72706d6c6664615e5a5855524843)],[(P 0x696461605e5d5b5857555451),(B 0x66645a58554f4c4b49 81 (P 0x61605d5448) (X 0x6d9070636151 LeafCert.inExtraK0)),(P 0x67619c6c69666463605d5a57545149484542403d3c39)],[(P 0x5b555451),(P 0x585554),(P 0x5e5a5554514e),(P 0x63605d5a575554514e4b)]]

theorem checkHp0_m4_54 : checkHp0Cert (-4) 0x1000009001200000048008040208200 54 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [81,84,96,99,120] hp0Cert_m4_54 = true := by rfl

def hp0Cert_m4_81 : List (List CertTree) :=
[[],[(P 0x6a676361605e5d5a585554)],[(P 0x6f6d6c6a6766605e5d5554),(P 0x67666463605e5d5b585754)],[(P 0x67615e5d),(P 0x6967)]]

theorem checkHp0_m4_81 : checkHp0Cert (-4) 0x1000009001200000048008040208200 81 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [84,96,99,120] hp0Cert_m4_81 = true := by rfl

def hp0Cert_m4_84 : List (List CertTree) :=
[[],[(P 0x66)],[(P 0x766c60),(P 0x67)]]

theorem checkHp0_m4_84 : checkHp0Cert (-4) 0x1000009001200000048008040208200 84 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [96,99,120] hp0Cert_m4_84 = true := by rfl

def hp0Cert_m4_96 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m4_96 : checkHp0Cert (-4) 0x1000009001200000048008040208200 96 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [99,120] hp0Cert_m4_96 = true := by rfl

def hp0Cert_m4_99 : List (List CertTree) :=
[[]]

theorem checkHp0_m4_99 : checkHp0Cert (-4) 0x1000009001200000048008040208200 99 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [120] hp0Cert_m4_99 = true := by rfl

def hp0Cert_m4_120 : List (List CertTree) :=
[]

theorem checkHp0_m4_120 : checkHp0Cert (-4) 0x1000009001200000048008040208200 120 (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) [] hp0Cert_m4_120 = true := by rfl

def treeCert_m4 : List (List (List CertTree)) := [hp0Cert_m4_9,hp0Cert_m4_15,hp0Cert_m4_21,hp0Cert_m4_30,hp0Cert_m4_39,hp0Cert_m4_51,hp0Cert_m4_54,hp0Cert_m4_81,hp0Cert_m4_84,hp0Cert_m4_96,hp0Cert_m4_99,hp0Cert_m4_120]

theorem checkTree_m4 : checkForSCert (-4) (inExtraK0 (-4)) (inExtra (-4)) (inLoss (-4)) treeCert_m4 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-4 : Int))) = 0x1000009001200000048008040208200 := by rfl
  have hA : (Nat.land 0x1000009001200000048008040208200 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1000009001200000048008040208200 = [9,15,21,30,39,51,54,81,84,96,99,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m4
  refine checkForSCertLoop_cons checkHp0_m4_9 ?_
  refine checkForSCertLoop_cons checkHp0_m4_15 ?_
  refine checkForSCertLoop_cons checkHp0_m4_21 ?_
  refine checkForSCertLoop_cons checkHp0_m4_30 ?_
  refine checkForSCertLoop_cons checkHp0_m4_39 ?_
  refine checkForSCertLoop_cons checkHp0_m4_51 ?_
  refine checkForSCertLoop_cons checkHp0_m4_54 ?_
  refine checkForSCertLoop_cons checkHp0_m4_81 ?_
  refine checkForSCertLoop_cons checkHp0_m4_84 ?_
  refine checkForSCertLoop_cons checkHp0_m4_96 ?_
  refine checkForSCertLoop_cons checkHp0_m4_99 ?_
  refine checkForSCertLoop_cons checkHp0_m4_120 ?_
  rfl

def hp1Cert_m3_5_29 : List CertTree :=
[]

theorem checkHp1_m3_5_29 : checkKAll (-3) (31) 5 29 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 29)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (peelOutside (31) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_29 = true := by rfl

def hp1Cert_m3_5_32 : List CertTree :=
[]

theorem checkHp1_m3_5_32 : checkKAll (-3) (34) 5 32 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 32)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (peelOutside (34) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_32 = true := by rfl

def hp1Cert_m3_5_35 : List CertTree :=
[]

theorem checkHp1_m3_5_35 : checkKAll (-3) (37) 5 35 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 35)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (peelOutside (37) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_35 = true := by rfl

def hp1Cert_m3_5_42 : List CertTree :=
[(P 0x6b)]

theorem checkHp1_m3_5_42 : checkKAll (-3) (44) 5 42 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 42)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_42 = true := by rfl

def hp1Cert_m3_5_47 : List CertTree :=
[(P 0x68605f5e)]

theorem checkHp1_m3_5_47 : checkKAll (-3) (49) 5 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 47)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (peelOutside (49) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_47 = true := by rfl

def hp1Cert_m3_5_50 : List CertTree :=
[]

theorem checkHp1_m3_5_50 : checkKAll (-3) (52) 5 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 50)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (peelOutside (52) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_50 = true := by rfl

def hp1Cert_m3_5_54 : List CertTree :=
[(B 0x8e665e 32 (P 0x6e) (P 0x6a)),(P 0x63615f5e),(P 0x66655e5c5b)]

theorem checkHp1_m3_5_54 : checkKAll (-3) (56) 5 54 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 54)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_54 = true := by rfl

def hp1Cert_m3_5_57 : List CertTree :=
[]

theorem checkHp1_m3_5_57 : checkKAll (-3) (59) 5 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 57)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_57 = true := by rfl

def hp1Cert_m3_5_60 : List CertTree :=
[(P 0x73695e5d5857),(P 0x5d),(P 0x5e5d),(P 0x5c5857)]

theorem checkHp1_m3_5_60 : checkKAll (-3) (62) 5 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 60)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_60 = true := by rfl

def hp1Cert_m3_5_74 : List CertTree :=
[(B 0x5655524f4d4c 24 (P 0x5c5853) (B 0 29 (P 0x61) (B 0 50 (P 0x6458) (B 0x6158 32 D (P 0x64))))),(P 0x5b),(P 0x5d5c54534f),(P 0x7054),(B 0x54 32 (P 0x55) (P 0x6a)),(P 0x56),(P 0x8d77695d57564f4c49)]

theorem checkHp1_m3_5_74 : checkKAll (-3) (76) 5 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 74)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_74 = true := by rfl

def hp1Cert_m3_5_77 : List CertTree :=
[(P 0x58)]

theorem checkHp1_m3_5_77 : checkKAll (-3) (79) 5 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 77)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_77 = true := by rfl

def hp1Cert_m3_5_80 : List CertTree :=
[(B 0x504f4c4948474645 29 D (B 0x52 32 (P 0x7355) (P 0x6a55))),(B 0x54504946454342 32 (P 0xa3675d584f) (B 0x694f 29 (P 0x70584c) (P 0x6458))),(P 0x6c625f5c58504d49),(P 0x8b8270504f),(B 0x50 42 (P 0x59) D),(P 0x5c5049),(B 0x504f48474542 24 (P 0x5c4d) (B 0 32 (P 0x705e) (B 0 42 (P 0x6e5f) (B 0 60 (P 0x5d4e) D))))]

theorem checkHp1_m3_5_80 : checkKAll (-3) (82) 5 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 80)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_80 = true := by rfl

def hp1Cert_m3_5_84 : List CertTree :=
[(P 0x665d514f4e4c4b494845),(P 0x655654524f),(B 0xa35e534f4a494845424140 24 (P 0x6b5f4d) (B 0x62 17 (P 0x51) (B 0x3f 42 (B 0x5f 47 D (P 0x5d)) (P 0x665f)))),(P 0x5c5750)]

theorem checkHp1_m3_5_84 : checkKAll (-3) (86) 5 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 84)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_84 = true := by rfl

def hp1Cert_m3_5_95 : List CertTree :=
[(B 0x4241393837 84 (P 0x3f36) (B 0x4845 24 (P 0x47403e) (B 0 42 (P 0x5950) (B 0 60 (P 0x574e) D)))),(B 0x544542413933 24 (P 0x4d474438) (B 0x38 74 (P 0x705e4c) (B 0x3a 42 (P 0x5f594a) (B 0 60 (P 0x5d5748) D)))),(B 0x534947464542413e39 42 (P 0x4a) (P 0x6c5f)),(P 0x704d4c4645424140),(B 0x674d4946454241 47 (P 0x5b4f) (B 0x554f 42 (P 0x50) (B 0 60 (P 0x4e) D))),(P 0x4c),(P 0x4d49),(B 0x4d4c454241 32 (P 0x6aaf705e463d) (B 0x4640 47 (P 0x5b554f) (P 0x5b554f))),(B 0x4542413a39 29 (P 0x4340) (B 0x3d 35 (P 0x4f49484340) (B 0 47 (P 0x4fa967584c49) (B 0 57 (P 0x58514b48) (B 0x4ca65e 54 (P 0x585654) (B 0 24 (B 0x534d47463e38 32 D (B 0 42 (B 0 50 D (B 0 60 (K 0) (P 0x48))) (P 0x4a))) (B 0x4d38 42 (P 0x58504a) (B 0 60 (P 0x574e48) D)))))))),(B 0x464542413937 42 (P 0x4c4a) (B 0 24 (P 0x936c5f534738) (B 0x4d38 60 (P 0x4c48) D))),(P 0x5048)]

theorem checkHp1_m3_5_95 : checkKAll (-3) (97) 5 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 95)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 95)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_95 = true := by rfl

def hp1Cert_m3_5_99 : List CertTree :=
[(B 0xad5d4e4b45403d3c3936 32 (P 0x54494643) (B 0xa654 74 (P 0x4f) (P 0x6152))),(B 0x69554e4942 29 (P 0x5d51) (P 0x6451)),(P 0x4f4845),(P 0x54524f48454440),(B 0xa065624a484541403d 35 (P 0x42) (P 0x5742)),(B 0x4540393634 29 (P 0x66605a545143423d3c) (B 0x43 74 (P 0x5654524f443d3a) (B 0x3d 32 (P 0x4946423f) (B 0x54 60 (P 0x605a524b) (B 0 77 (B 0xb5a06541 24 (P 0x4637) (B 0 50 (P 0x827b7548) (B 0 54 (P 0x605548) (B 0 35 (B 0x57514842 42 (B 0 47 (B 0 57 (X 0 LeafCert.inExtraK0) (P 0x4e)) (P 0x64)) (P 0x49)) (P 0x66575142))))) (B 0x4f3a 42 (B 0xa69183746e50 24 (P 0x46) (B 0 35 D (B 0 47 (B 0 54 D (B 0 57 (B 0 80 (P 0x37) (K 0)) (P 0x4e))) (P 0x5d)))) (B 0 35 (B 0x6d57494842 47 (P 0x5e) (B 0 57 (P 0x4e) (B 0 24 (B 0 80 (P 0x46) (P 0x37)) (B 0 80 (P 0x37) (B 0 50 (B 0 54 (X 0 LeafCert.inExtraK0) (P 0x51)) (B 0 54 (P 0x51) (P 0x6460))))))) (P 0x6d66a75e574942)))))))),(P 0x4140)]

theorem checkHp1_m3_5_99 : checkKAll (-3) (101) 5 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 99)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_99 = true := by rfl

def hp1Cert_m3_5_110 : List CertTree :=
[(B 0x443332312a2928 24 (P 0x4e4d4741403e38372f) (B 0x3e 99 (P 0x4d4341403a39363027) (B 0x39 84 (P 0x484541403f3736) (B 0x45 42 (P 0x53504a41) (B 0 60 (P 0x605d574e) D))))),(B 0x4239373332 42 (P 0x7453af4a) (B 0 57 (P 0x6f6e6c59) (B 0 24 (P 0x9e936e41403e38) (B 0x413e 54 (P 0x5f5c56) (B 0 60 (P 0x655d5c) (B 0 84 (P 0x4845403f) D)))))),(P 0x6e6b4d424140),(B 0x4543423e3937 50 (P 0x4946) (B 0x49 74 D (B 0x40 47 (P 0x5b46) (B 0x46 77 (P 0x3d) (P 0x6d64))))),(B 0x45423e39 80 (P 0x4f4c433d) (B 0x553a 77 (P 0x675e403d) (B 0x3d 47 (P 0x46) (P 0x4f46)))),(P 0x4c4543423e),(P 0x4542),(P 0x58),(B 0x734542 47 (P 0x5b554f) (P 0x46)),(P 0x5e4c4542403e),(P 0x4c4543423e3d),(B 0x423937 84 (P 0x41b257544845403f) (B 0x4845 29 (P 0x4643403d) (B 0x3d 24 (P 0x41403e38) (B 0 42 (P 0x53504a) (B 0 60 (P 0x605d57) D))))),(B 0x42403e 24 (B 0x4d41 95 (P 0x503d) (B 0x3d 35 D (P 0x57))) (P 0x4d41))]

theorem checkHp1_m3_5_110 : checkKAll (-3) (112) 5 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 110)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_110 = true := by rfl

def t_m3_5_119_0 : CertTree := (B 0x4e3b3533312b2a2928 24 (P 0x44403d3837342f) (B 0x44 42 (P 0x59564a41) (B 0 54 (P 0x6562564d) (B 0 57 (P 0x68655950) (B 0 60 (P 0x6b685c53) (B 0 84 (P 0x74726660543f) (B 0 99 (P 0x45403d39373430) D)))))))
theorem ct_m3_5_119_0 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 14 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_0 = true := by rfl
def t_m3_5_119_1 : CertTree := (B 0x3f3b35342e 57 (P 0xafac969268) (B 0 60 (P 0x5c5551aba97769685a) (B 0 42 (P 0x746c59564a) (B 0 54 (P 0x716b655650) (B 0 84 (P 0x807d7574) (B 0 99 (P 0x8f6c48423a3933) (B 0x4539 24 (P 0x4441403d3832) D)))))))
theorem ct_m3_5_119_1 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 17 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_1 = true := by rfl
def t_m3_5_119_2 : CertTree := (B 0x3b35312f2a242322 14 (P 0x4e4d4744413a) (B 0x2e29 32 (P 0x53474441403a28) (B 0x40 54 (P 0x4e413e) (B 0x3e 29 (P 0x5851aeaba8a27533) (B 0 57 (P 0x4b41) (B 0x41 99 (B 0x47443a3921 60 (P 0x68) (P 0x60)) (P 0x5d453933)))))))
theorem ct_m3_5_119_2 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 24 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_2 = true := by rfl
def t_m3_5_119_3 : CertTree := (B 0x46403b39383533312a2928 14 D (B 0x433d2e 35 D (P 0x67642b)))
theorem ct_m3_5_119_3 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 29 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_3 = true := by rfl
def t_m3_5_119_4 : CertTree := (B 0x403b393831 57 (P 0x4c44) (B 0x634e 14 (P 0x4c) (B 0x342e 80 (P 0x4c) (P 0x4c464337))))
theorem ct_m3_5_119_4 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 32 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_4 = true := by rfl
def t_m3_5_119_5 : CertTree := (B 0x4a403b393831 42 (P 0x867c74594f483532) (B 0x35 54 (P 0x4d413e) (B 0 57 (P 0x504f4441) (B 0 60 (P 0x534f4744) (B 0 84 (P 0x3f3330) D)))))
theorem ct_m3_5_119_5 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 35 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_5 = true := by rfl
def t_m3_5_119_6 : CertTree := (P 0x48403b3938)
theorem ct_m3_5_119_6 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 42 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_6 = true := by rfl
def t_m3_5_119_7 : CertTree := (P 0x584f4946403b)
theorem ct_m3_5_119_7 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 47 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_7 = true := by rfl
def t_m3_5_119_8 : CertTree := (B 0x736a645549403b 14 D (P 0x43))
theorem ct_m3_5_119_8 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 50 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_119_8 = true := by rfl
def t_m3_5_119_9 : CertTree := (P 0x706a645549403b)
theorem ct_m3_5_119_9 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 74 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_119_9 = true := by rfl
def t_m3_5_119_10 : CertTree := (P 0x584f4946403b)
theorem ct_m3_5_119_10 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 77 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_119_10 = true := by rfl
def t_m3_5_119_11 : CertTree := (B 0x403b393835 47 (P 0x735e584f46) (P 0x735846))
theorem ct_m3_5_119_11 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 80 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_119_11 = true := by rfl
def t_m3_5_119_12 : CertTree := (B 0xa657544842403f3b3938 14 D (B 0x43 42 (B 0x5335 29 (P 0x4d) (B 0 47 (B 0 54 D (B 0 57 (P 0x44) (B 0 60 (P 0x47) (B 0 77 (K 0) (P 0x3a))))) (P 0x5d))) (P 0x4a35)))
theorem ct_m3_5_119_12 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 84 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_119_12 = true := by rfl
def t_m3_5_119_13 : CertTree := (B 0x4d3b3938312a29 42 (P 0x4a32) (B 0x4a 54 (P 0x563e) (B 0 57 (P 0x5941) (B 0 60 (P 0x5c44) (B 0 84 (P 0x4830) D)))))
theorem ct_m3_5_119_13 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 95 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_119_13 = true := by rfl
def t_m3_5_119_14 : CertTree := (B 0xca453b393831302a29 32 (P 0x44403f2b) (B 0x40342b 14 (P 0x44423c3a35) (B 0 35 (P 0x59524f4a4843) (B 0x432e 29 (P 0x44423c) (B 0 54 (P 0x565041) (B 0 50 (P 0x968f8c7566) (B 0 60 (P 0x605d5647) (B 0 74 (P 0x5e5b5952) (B 0 80 (P 0x6f6b5b46) (B 0 95 (P 0x3d28) (B 0 84 (B 0xbca7575142 42 (B 0x35 47 (B 0 57 (B 0 77 (K 0) (P 0x3a)) (P 0x44)) (P 0x5d)) (P 0x4a35)) (B 0x484233 42 (B 0x4a35 57 (P 0x5344) (B 0 47 (P 0x5d4e) (B 0 77 (P 0x493a) (X 0 LeafCert.inExtraK0)))) (B 0x4a35 57 (B 0x44 47 (B 0 77 (K 0) (P 0x3a)) (P 0x4e)) (P 0x5944))))))))))))))
theorem ct_m3_5_119_14 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 99 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_119_14 = true := by rfl
def t_m3_5_119_15 : CertTree := (B 0x3b352a29 24 (P 0x614d4744383734332f) (B 0x38 42 (P 0x4643bcbb534a4441) (B 0x4a44 54 (P 0x6562564d) (B 0 57 (P 0x68655950) (B 0 60 (P 0x6b685c53) (B 0 84 (P 0x8374726f66543f) (B 0 99 (P 0x464339373430) D)))))))
theorem ct_m3_5_119_15 : checkOneKTree (-3) (121) 5 119 0x804008801124001244840921024020 0x800000000000000000000000000020 0x4a0190c325860a4c908964224800 110 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_119_15 = true := by rfl
def hp1Cert_m3_5_119 : List CertTree := [t_m3_5_119_0,t_m3_5_119_1,t_m3_5_119_2,t_m3_5_119_3,t_m3_5_119_4,t_m3_5_119_5,t_m3_5_119_6,t_m3_5_119_7,t_m3_5_119_8,t_m3_5_119_9,t_m3_5_119_10,t_m3_5_119_11,t_m3_5_119_12,t_m3_5_119_13,t_m3_5_119_14,t_m3_5_119_15]

theorem checkHp1_m3_5_119 : checkKAll (-3) (121) 5 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 119)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 119)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_119 = true := by
  have hPc : (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 119)) = 0x804008801124001244840921024020 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 119)) = 0x800000000000000000000000000020 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 119)) (-3))))) = 0x4a0190c325860a4c908964224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m3_5_119
  refine checkKAll_of_dirs (cs1 := [t_m3_5_119_9,t_m3_5_119_10,t_m3_5_119_11,t_m3_5_119_12,t_m3_5_119_13,t_m3_5_119_14,t_m3_5_119_15]) (aBits := [14,17,24,29,32,35,42,47,50,54,57,60]) (bBits := [74,77,80,84,95,99,110]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m3_5_119_0 ?_; refine checkKDirList_cons_tree ct_m3_5_119_1 ?_; refine checkKDirList_cons_tree ct_m3_5_119_2 ?_; refine checkKDirList_cons_tree ct_m3_5_119_3 ?_; refine checkKDirList_cons_tree ct_m3_5_119_4 ?_; refine checkKDirList_cons_tree ct_m3_5_119_5 ?_; refine checkKDirList_cons_tree ct_m3_5_119_6 ?_; refine checkKDirList_cons_tree ct_m3_5_119_7 ?_; refine checkKDirList_cons_tree ct_m3_5_119_8 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_tree ct_m3_5_119_9 ?_; refine checkKDirList_cons_tree ct_m3_5_119_10 ?_; refine checkKDirList_cons_tree ct_m3_5_119_11 ?_; refine checkKDirList_cons_tree ct_m3_5_119_12 ?_; refine checkKDirList_cons_tree ct_m3_5_119_13 ?_; refine checkKDirList_cons_tree ct_m3_5_119_14 ?_; refine checkKDirList_cons_tree ct_m3_5_119_15 ?_; rfl

def t_m3_5_120_0 : CertTree := (B 0x3128211f1e 99 (B 0x45403933302d2b2a2724 29 (P 0x5a544b3c3a) (B 0xbb5d4b3c 32 (P 0x423f3a) (P 0x61543a))) (B 0 29 (B 0x4b2d2a 50 (P 0xb3ac755a544e45403f) (B 0 84 (P 0x544e484543403a393433302b) (B 0 35 (B 0x393024 47 (P 0x45403c3a3734332e2b) (B 0x45 77 (P 0x635d5a57) (B 0xb3ad5a 80 (B 0x5d 24 (P 0x4847342f2e) (P 0x47342e25)) (P 0x645d)))) (B 0xbb483930 80 (B 0xad5a 54 (P 0x645d585647) (P 0x504f4543)) (P 0x7054514543423a))))) (B 0x4b332a 35 (B 0x39302d24 47 (P 0x49403c3a37342e2b) (B 0x453c 60 (P 0x9b9a6f4f4e) (B 0x4e 50 (P 0x9d57543d3a2b) (B 0x48 95 (P 0x524d4c42342b) (B 0x2b 57 (B 0x9d9668 74 (P 0x57463d) (P 0x6f6e5e57)) (P 0x665d55514f)))))) (B 0x423930 95 (B 0x4d2b 42 (P 0x6145cbbb6e59504a) (B 0x50 24 (P 0x74715c4741403e38) (B 0 110 (P 0x7567533c37342d251c) (B 0x2e25 74 (P 0x6c694f4c403d34) (B 0x40 47 (P 0x52453c) (B 0xcb713c 84 (B 0x75 50 (P 0x3f) (B 0x483f 32 (B 0x2d 54 (P 0x43) (B 0 57 (P 0x46) (B 0 60 (P 0x49) (B 0 77 (P 0x4f) (B 0 80 D (X 0 LeafCert.inExtraK0)))))) (P 0x362d))) (P 0x6c4fa775))))))) (B 0x342b 54 (B 0x755f54 80 (P 0x5856554c47) (P 0x5d565550)) (B 0x54 77 (P 0x6146c2b3b2915f) (B 0 57 (P 0xa0968c6c68675a50) (B 0 80 (P 0x52514c45433c3a) (B 0 47 (P 0x6f6d645d5145) (B 0x453c 60 (P 0x57c2a1a09c938a706f) (B 0 32 (B 0xc264634f4e 84 (B 0xcb7336 50 (P 0x48) (P 0x3f)) (P 0xcbc17336)) (B 0x73514f4e2d 42 (P 0x654a40) (P 0x585740)))))))))))))
theorem ct_m3_5_120_0 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 14 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_0 = true := by rfl
def t_m3_5_120_1 : CertTree := (B 0x403331302e2d 35 (P 0x3d3c3a39) (B 0x42 24 (P 0x6b4d474643373432) (B 0 47 (P 0x4948453f3c39) (B 0 74 (P 0x9d6968) (B 0xbbb8aca969 84 (P 0xa75754) (B 0x54 32 (P 0x4e3f) (B 0x3f 29 (P 0x3c) (P 0x64))))))))
theorem ct_m3_5_120_1 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 17 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_1 = true := by rfl
def t_m3_5_120_2 : CertTree := (P 0x4543413a3832312e28)
theorem ct_m3_5_120_2 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 24 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_2 = true := by rfl
def t_m3_5_120_3 : CertTree := (B 0x4b45393433312e2d 42 (P 0x494437) (B 0x37 80 (P 0x645d5c5a) (B 0x4c3a 35 (P 0x4230) (P 0x705a4230))))
theorem ct_m3_5_120_3 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 29 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_3 = true := by rfl
def t_m3_5_120_4 : CertTree := (B 0x4239343331302e 47 D (B 0x453c 80 (P 0x473a) (B 0x3a 54 (P 0x43) (B 0x6455 42 (P 0x37) (B 0 60 (P 0x4e) (B 0 74 (P 0x40) (B 0 77 (P 0x3d) (B 0 57 (P 0x46) (P 0x634f)))))))))
theorem ct_m3_5_120_4 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 32 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_4 = true := by rfl
def t_m3_5_120_5 : CertTree := (B 0x4239343331 57 (P 0x6f5352514f) (B 0x7451 54 (P 0x724c) (B 0xb34c 80 (P 0x6b625c) (P 0x43))))
theorem ct_m3_5_120_5 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 35 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_5 = true := by rfl
def t_m3_5_120_6 : CertTree := (B 0x59444239 74 (P 0x45af6e696865) (P 0xaa6940))
theorem ct_m3_5_120_6 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 42 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_6 = true := by rfl
def t_m3_5_120_7 : CertTree := (B 0x725d45 60 (P 0x564e49) (P 0x5b4e49))
theorem ct_m3_5_120_7 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 47 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_7 = true := by rfl
def t_m3_5_120_8 : CertTree := (P 0x58)
theorem ct_m3_5_120_8 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 57 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_5_120_8 = true := by rfl
def t_m3_5_120_9 : CertTree := (P 0x42)
theorem ct_m3_5_120_9 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 80 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_120_9 = true := by rfl
def t_m3_5_120_10 : CertTree := (B 0xbb534d33312e 42 (P 0xaa5937) (B 0x37 77 (P 0x7574716e403d3a) (B 0x423d 54 (P 0x8372655c) (B 0x5c4c 60 (P 0x6f6b6962) (B 0x62 47 (P 0x6c453c) (B 0x3c 84 (B 0x75 32 (B 0x2d 50 (B 0 57 (P 0x46) (B 0 74 D (B 0 80 D (X 0 LeafCert.inExtraK0)))) (P 0x3f)) (P 0x362d)) (P 0x6ca075)))))))
theorem ct_m3_5_120_10 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 95 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_120_10 = true := by rfl
def t_m3_5_120_11 : CertTree := (B 0x454039 32 (P 0x63554f4e423f) (B 0x3a 77 (P 0xac92744f4a) (B 0x4f 84 (P 0x67a76c43) (B 0x43 47 (B 0x5d49 57 (P 0x53) (P 0x68)) (P 0x5d49)))))
theorem ct_m3_5_120_11 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 99 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_120_11 = true := by rfl
def t_m3_5_120_12 : CertTree := (B 0x322924211f 24 (P 0x6b5c4d474443413e382f) (B 0x443e2e25 99 (P 0x4340393734333127) (B 0 57 (P 0x9f9081726f63bebc96685c4d) (B 0 29 (P 0x8d744b45393433312d2a) (B 0x4b332a 42 (P 0x6e5345b6594a41) (B 0x41 95 (P 0x75534d3d3c342d2b) (B 0x62342b 17 (P 0x27) (B 0x421e 47 (P 0x747363453c) (B 0x4f3c 54 (P 0x7b75564d4c) (B 0x4d4c 60 (P 0x6f5c53) (B 0x53 74 (B 0x57 32 (P 0x2d) (P 0x40)) (P 0x6057))))))))))))
theorem ct_m3_5_120_12 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 110 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_120_12 = true := by rfl
def t_m3_5_120_13 : CertTree := (B 0x3b352b2a2921201f1e 24 (P 0x574d4b47443834332f) (B 0x4438 35 (P 0x4a3a39) (B 0 99 (P 0x4a3a393433) (B 0x42 42 (P 0x986e4a41) (B 0x4b4a 57 (P 0x6350) (P 0x6259))))))
theorem ct_m3_5_120_13 : checkOneKTree (-3) (122) 5 120 0x1804008801124001244840921024020 0x1000000000000000000000000000020 0x20190c325860a4c908964220000 119 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_5_120_13 = true := by rfl
def hp1Cert_m3_5_120 : List CertTree := [t_m3_5_120_0,t_m3_5_120_1,t_m3_5_120_2,t_m3_5_120_3,t_m3_5_120_4,t_m3_5_120_5,t_m3_5_120_6,t_m3_5_120_7,t_m3_5_120_8,t_m3_5_120_9,t_m3_5_120_10,t_m3_5_120_11,t_m3_5_120_12,t_m3_5_120_13]

theorem checkHp1_m3_5_120 : checkKAll (-3) (122) 5 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 120)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 120)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_5_120 = true := by
  have hPc : (Nat.land 0x1804008801124001244840921024020 (rangeMask 5 120)) = 0x1804008801124001244840921024020 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000000000020 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 120)) (-3))))) = 0x20190c325860a4c908964220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m3_5_120
  refine checkKAll_of_dirs (cs1 := [t_m3_5_120_9,t_m3_5_120_10,t_m3_5_120_11,t_m3_5_120_12,t_m3_5_120_13]) (aBits := [14,17,24,29,32,35,42,47,50,54,57,60]) (bBits := [74,77,80,84,95,99,110,119]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m3_5_120_0 ?_; refine checkKDirList_cons_tree ct_m3_5_120_1 ?_; refine checkKDirList_cons_tree ct_m3_5_120_2 ?_; refine checkKDirList_cons_tree ct_m3_5_120_3 ?_; refine checkKDirList_cons_tree ct_m3_5_120_4 ?_; refine checkKDirList_cons_tree ct_m3_5_120_5 ?_; refine checkKDirList_cons_tree ct_m3_5_120_6 ?_; refine checkKDirList_cons_tree ct_m3_5_120_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m3_5_120_8 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m3_5_120_9 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m3_5_120_10 ?_; refine checkKDirList_cons_tree ct_m3_5_120_11 ?_; refine checkKDirList_cons_tree ct_m3_5_120_12 ?_; refine checkKDirList_cons_tree ct_m3_5_120_13 ?_; rfl

def hp0Cert_m3_5 : List (List CertTree) := [hp1Cert_m3_5_29,hp1Cert_m3_5_32,hp1Cert_m3_5_35,hp1Cert_m3_5_42,hp1Cert_m3_5_47,hp1Cert_m3_5_50,hp1Cert_m3_5_54,hp1Cert_m3_5_57,hp1Cert_m3_5_60,hp1Cert_m3_5_74,hp1Cert_m3_5_77,hp1Cert_m3_5_80,hp1Cert_m3_5_84,hp1Cert_m3_5_95,hp1Cert_m3_5_99,hp1Cert_m3_5_110,hp1Cert_m3_5_119,hp1Cert_m3_5_120]

theorem checkHp0_m3_5 : checkHp0Cert (-3) 0x1804008801124001244840921024020 5 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [14,17,24,29,32,35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_5 = true := by
  unfold hp0Cert_m3_5
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_5_120 ?_
  rfl

def hp1Cert_m3_14_24 : List CertTree :=
[]

theorem checkHp1_m3_14_24 : checkKAll (-3) (35) 14 24 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 24)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_24 = true := by rfl

def hp1Cert_m3_14_29 : List CertTree :=
[(P 0x6b)]

theorem checkHp1_m3_14_29 : checkKAll (-3) (40) 14 29 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 29)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (peelOutside (40) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_29 = true := by rfl

def hp1Cert_m3_14_32 : List CertTree :=
[]

theorem checkHp1_m3_14_32 : checkKAll (-3) (43) 14 32 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 32)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (peelOutside (43) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_32 = true := by rfl

def hp1Cert_m3_14_35 : List CertTree :=
[]

theorem checkHp1_m3_14_35 : checkKAll (-3) (46) 14 35 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 35)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (peelOutside (46) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_35 = true := by rfl

def hp1Cert_m3_14_42 : List CertTree :=
[(B 0x736c696664 24 (P 0x5b) (B 0 29 (P 0x5e) (X 0 LeafCert.inExtraK0)))]

theorem checkHp1_m3_14_42 : checkKAll (-3) (53) 14 42 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 42)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_42 = true := by rfl

def hp1Cert_m3_14_47 : List CertTree :=
[]

theorem checkHp1_m3_14_47 : checkKAll (-3) (58) 14 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 47)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (peelOutside (58) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_47 = true := by rfl

def hp1Cert_m3_14_50 : List CertTree :=
[(B 0x736c696564615c 29 (B 0x60 24 (P 0x53) (B 0 35 (X 0 LeafCert.inExtraK0) (P 0x58))) (P 0x7560))]

theorem checkHp1_m3_14_50 : checkKAll (-3) (61) 14 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 50)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_50 = true := by rfl

def hp1Cert_m3_14_54 : List CertTree :=
[(P 0x666563)]

theorem checkHp1_m3_14_54 : checkKAll (-3) (65) 14 54 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 54)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_54 = true := by rfl

def hp1Cert_m3_14_57 : List CertTree :=
[(P 0x67),(P 0x716d6c6461605e5d5552),(P 0x736d6c6461605e5d5a5552),(B 0x64615d5a55 42 (B 0x736c65 35 (P 0x57) (P 0x74)) (P 0x757465))]

theorem checkHp1_m3_14_57 : checkKAll (-3) (68) 14 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 57)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 57)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_57 = true := by rfl

def hp1Cert_m3_14_60 : List CertTree :=
[(P 0x62615a),(B 0x928e73716c695552 24 (P 0x6a65) (B 0x75 35 D (B 0 42 (P 0x54) (X 0 LeafCert.inExtraK0)))),(P 0x61),(P 0x6a6967635d5b5a),(P 0x61),(P 0x6664615f),(P 0x6964615b5a),(P 0x6963605d5b5a)]

theorem checkHp1_m3_14_60 : checkKAll (-3) (71) 14 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 60)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_60 = true := by rfl

def hp1Cert_m3_14_74 : List CertTree :=
[(B 0x6156514e4d4b44 42 (P 0x50) D),(B 0x705e5b5652514e4d4b 42 (P 0x50) D),(P 0x555251),(P 0x5b585652514f4e4d),(B 0x7e776c625a564e4d44 29 (B 0x6f69605d 35 D (B 0 42 (P 0x50) (B 0 47 (P 0x4f) (B 0 50 (P 0x4c) (B 0 54 D (X 0 LeafCert.inExtraK0)))))) (P 0x43))]

theorem checkHp1_m3_14_74 : checkKAll (-3) (85) 14 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 74)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_74 = true := by rfl

def hp1Cert_m3_14_77 : List CertTree :=
[(B 0x6255 57 (P 0x74) (P 0x5d)),(B 0x6255534b41 60 (P 0x4e3f) (B 0x70 47 (P 0x5b4f49) (B 0x644c 42 (B 0x605f4a 57 (P 0x5942) (B 0x6e42 35 (B 0x745e 50 (B 0 54 D (X 0 LeafCert.inExtraK0)) (P 0x49)) (P 0x43))) D))),(B 0x5f555352 42 (P 0x59) D),(B 0x6655534e4b46 42 (B 0x746e6c5e594a 47 D (B 0 50 (P 0x49) (B 0 54 D (X 0 LeafCert.inExtraK0)))) D),(P 0x5f595552514e4b),(P 0x524f4e4c4b),(B 0x6c5d555346 42 (P 0x6f605f594a) D),(P 0x625a555351)]

theorem checkHp1_m3_14_77 : checkKAll (-3) (88) 14 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 77)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_77 = true := by rfl

def hp1Cert_m3_14_80 : List CertTree :=
[(B 0x55504b473e 35 (P 0xa08e8b70665d574943) (B 0x5f43 50 (P 0x5e5c5852) (B 0x51a6676458524c 42 (P 0x4a) (B 0 60 (B 0x42 47 (P 0x5e) (B 0 54 D (X 0 LeafCert.inExtraK0))) D)))),(B 0x5c5250 50 (P 0x5e5855) (P 0x6158)),(P 0x85706d5c55504e4b494746),(P 0x5c5a5552),(P 0x685c5551504e494746),(B 0x51504f4e4c4b 35 (B 0x5e5b55 29 D (P 0x52)) (P 0x705e))]

theorem checkHp1_m3_14_80 : checkKAll (-3) (91) 14 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 80)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_80 = true := by rfl

def hp1Cert_m3_14_84 : List CertTree :=
[(B 0x5b5855524e4d 47 (P 0x63) (P 0x71)),(B 0x605754514e4c4b 50 (P 0x5c) (P 0x67)),(P 0x5d5754514e),(P 0x5754),(P 0x5655524e4d),(B 0x5f55524e4b4a 50 (P 0x66) (P 0x6e))]

theorem checkHp1_m3_14_84 : checkKAll (-3) (95) 14 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 84)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_84 = true := by rfl

def hp1Cert_m3_14_95 : List CertTree :=
[(B 0x5c524e4d4b474443 57 (B 0x625f 47 D (P 0x71)) (P 0x5d)),(P 0x7058554e4d4b),(B 0x674f4e4d4c4b 47 D (P 0x6a55)),(P 0x6a5e524e4d4c4b),(P 0x705e524e4d4c4b),(B 0x675b4f4e4d4c4b 50 (P 0x58) (P 0x73)),(P 0x5b58554e4d4b),(P 0x5c524e4d4b484543)]

theorem checkHp1_m3_14_95 : checkKAll (-3) (106) 14 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 95)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_95 = true := by rfl

def hp1Cert_m3_14_99 : List CertTree :=
[(B 0x524e4b47433e2f2827 74 (P 0x565349) (B 0x9a62 57 (P 0x5e979474) (P 0x5d))),(P 0x524e4c4b4845),(B 0x524b403d3a393330 50 (P 0x4e4c3c) (P 0x3f)),(B 0x4e3d3a33 29 (P 0x514b) (B 0x524b 54 (P 0x84755c514543) (B 0x4843 42 (P 0x535037) (B 0x37 47 (P 0x54514f3c) (B 0x55513c 74 (P 0x6a5e5b4d) (B 0x6a34 50 D (B 0x746657 57 (P 0x5d) (P 0x67)))))))),(P 0x53504e3d3a39),(P 0x5d55544f4e3d),(P 0x6b6a655c5b4b494845),(P 0x46),(B 0x7e77706f69645b5a4e45 29 (P 0x60) (P 0x51)),(B 0x684e4d3d3936 47 (P 0x4f4c3c) (B 0x63553c 54 (P 0x5c5b48) (B 0x986f6a5b48 29 (P 0x5251) (P 0x43)))),(P 0x726e5f534e4b4a),(B 0x55504e473a393633 57 (P 0x75726b685c5a4645) (B 0x4645 29 (P 0x74605a4b3d) (P 0x6c4b3d))),(B 0x9e604e4c4b4845 50 (P 0x65) (P 0x7567)),(B 0x4e4d4b433c3a3938 24 (P 0x635c524741) (P 0x635c52413d))]

theorem checkHp1_m3_14_99 : checkKAll (-3) (110) 14 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 99)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_99 = true := by rfl

def t_m3_14_110_0 : CertTree := (B 0x5c524e4d4b47433e3c3834 95 D (B 0x5f41 57 (B 0x8a7462 29 D (B 0 32 D (B 0 35 (P 0x73) (B 0 42 D (B 0 47 (B 0 74 (P 0x49) (B 0 77 (B 0 84 (P 0x42) (B 0 99 (P 0x33) (K 0))) (P 0x49))) (P 0x71)))))) (P 0x5d)))
theorem ct_m3_14_110_0 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 24 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_0 = true := by rfl
def t_m3_14_110_1 : CertTree := (B 0x4644413e3c373433322d282524201f 54 (P 0x756b6562494235) (B 0xa275 35 (P 0x4f4c4922) (B 0x43 80 (P 0x705b4cb564552b) (B 0x70643a2b 77 (B 0xb26d 47 (P 0x2e) (B 0x4c 42 (P 0x29) (B 0 50 D (B 0 57 (P 0x38) (B 0 60 (P 0x3b) (B 0 84 (P 0x27) D)))))) (P 0x6d67)))))
theorem ct_m3_14_110_1 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 29 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_1 = true := by rfl
def t_m3_14_110_2 : CertTree := (B 0x4f4e4c4442403e3d3c3a 42 (P 0x41) (B 0 50 (P 0x94856d) (B 0 74 (P 0x615b) (B 0x49 80 (B 0x43 47 D (B 0 54 (P 0x4d) (B 0 57 (P 0x50) (B 0 60 (P 0x53) (B 0 84 (P 0x3f) D))))) (P 0x6a5b43)))))
theorem ct_m3_14_110_2 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 32 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_2 = true := by rfl
def t_m3_14_110_3 : CertTree := (B 0x4e4b3c33322d2928 29 (P 0x52) (B 0x37 80 (P 0xb291705b4d4643b55855512e) (B 0xb252432e 47 (P 0xa991635b55513a) (B 0x664db555 77 (P 0x494631) (P 0x736d6a4f46)))))
theorem ct_m3_14_110_3 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 35 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_3 = true := by rfl
def t_m3_14_110_4 : CertTree := (B 0x5546b85f53504e4b44413e3c332d2c 74 (P 0x716e64524d4a) (P 0x514d))
theorem ct_m3_14_110_4 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 42 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_4 = true := by rfl
def t_m3_14_110_5 : CertTree := (B 0x4f44413c3a3332 60 (P 0x533b) D)
theorem ct_m3_14_110_5 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 47 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_5 = true := by rfl
def t_m3_14_110_6 : CertTree := (P 0x584d46b87c75644944413c3a)
theorem ct_m3_14_110_6 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 50 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_6 = true := by rfl
def t_m3_14_110_7 : CertTree := (B 0x776b68655653434241 29 (B 0x5c 47 (P 0x5f) (B 0 50 (P 0x62) (X 0 LeafCert.inExtraK0))) (P 0x4d))
theorem ct_m3_14_110_7 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 60 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_110_7 = true := by rfl
def t_m3_14_110_8 : CertTree := (B 0xb8644944413c3a 29 (B 0x5b524d433d 60 (B 0x3e 54 D (X 0 LeafCert.inExtraK0)) D) (P 0x4c46433d))
theorem ct_m3_14_110_8 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 74 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_110_8 = true := by rfl
def t_m3_14_110_9 : CertTree := (B 0x4f44413c3a3332 60 (P 0x533b) D)
theorem ct_m3_14_110_9 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 77 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_110_9 = true := by rfl
def t_m3_14_110_10 : CertTree := (B 0x4443413c33322d 60 (B 0x776f6c6b69685a53423e3b 29 (B 0xb260 47 (P 0x31) (B 0 50 (P 0x61) (B 0 54 D (B 0 74 D (X 0 LeafCert.inExtraK0))))) (P 0x3d)) D)
theorem ct_m3_14_110_10 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 80 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_110_10 = true := by rfl
def t_m3_14_110_11 : CertTree := (P 0x4d4b4843)
theorem ct_m3_14_110_11 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 84 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_110_11 = true := by rfl
def t_m3_14_110_12 : CertTree := (B 0x44413c3733322d282420 35 (P 0x4f4c49221f) (B 0x25 60 (P 0x69685c4643423e3b) (B 0x3e 54 (P 0x6665625f46434235) (B 0x5c 42 (P 0xa58a6e665f5646342c29) (B 0x4329 84 (P 0x51484627) D)))))
theorem ct_m3_14_110_12 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 95 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_110_12 = true := by rfl
def t_m3_14_110_13 : CertTree := (B 0x3933322b2928201c 32 (P 0x4d494845444322) (B 0x4e2d 42 (P 0x4d4b4544433e3c3a342c) (B 0x44 57 (P 0x534d453e3c3b) (B 0x45 54 (P 0x504d3c3a38) (B 0 47 (P 0x65b8a763543c) (P 0x5c524d43bbb5b19265633c))))))
theorem ct_m3_14_110_13 : checkOneKTree (-3) (121) 14 110 0x4008801124001244840921024000 0x4000000000000000000000004000 0xb0020190c325860a4c908964220024 99 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_110_13 = true := by rfl
def hp1Cert_m3_14_110 : List CertTree := [t_m3_14_110_0,t_m3_14_110_1,t_m3_14_110_2,t_m3_14_110_3,t_m3_14_110_4,t_m3_14_110_5,t_m3_14_110_6,t_m3_14_110_7,t_m3_14_110_8,t_m3_14_110_9,t_m3_14_110_10,t_m3_14_110_11,t_m3_14_110_12,t_m3_14_110_13]

theorem checkHp1_m3_14_110 : checkKAll (-3) (121) 14 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 110)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 110)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_110 = true := by
  have hPc : (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 110)) = 0x4008801124001244840921024000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 110)) = 0x4000000000000000000000004000 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 110)) (-3))))) = 0xb0020190c325860a4c908964220024 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m3_14_110
  refine checkKAll_of_dirs (cs1 := [t_m3_14_110_8,t_m3_14_110_9,t_m3_14_110_10,t_m3_14_110_11,t_m3_14_110_12,t_m3_14_110_13]) (aBits := [17,24,29,32,35,42,47,50,54,57,60]) (bBits := [74,77,80,84,95,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m3_14_110_0 ?_; refine checkKDirList_cons_tree ct_m3_14_110_1 ?_; refine checkKDirList_cons_tree ct_m3_14_110_2 ?_; refine checkKDirList_cons_tree ct_m3_14_110_3 ?_; refine checkKDirList_cons_tree ct_m3_14_110_4 ?_; refine checkKDirList_cons_tree ct_m3_14_110_5 ?_; refine checkKDirList_cons_tree ct_m3_14_110_6 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m3_14_110_7 ?_; rfl
  · refine checkKDirList_cons_tree ct_m3_14_110_8 ?_; refine checkKDirList_cons_tree ct_m3_14_110_9 ?_; refine checkKDirList_cons_tree ct_m3_14_110_10 ?_; refine checkKDirList_cons_tree ct_m3_14_110_11 ?_; refine checkKDirList_cons_tree ct_m3_14_110_12 ?_; refine checkKDirList_cons_tree ct_m3_14_110_13 ?_; rfl

def hp1Cert_m3_14_119 : List CertTree :=
[(P 0x4e4d4947443e3c3b3a),(B 0x443c3b383735 42 (P 0x4a41) (B 0 47 (P 0x4643) (B 0 54 (P 0x564d) (B 0 57 (P 0x5950) (B 0 60 (P 0x5c53) (B 0 84 (P 0x746b) (B 0 99 (P 0x4239) D))))))),(B 0x42403c3b3a38 47 (P 0x5846) (B 0x46 95 D (B 0x553d 50 (P 0x6d5b) (P 0x49)))),(P 0x44),(B 0x4e3c3b353331 24 (P 0x3e382f) (B 0x44 42 (P 0x504a41) (B 0 54 (P 0x5c564d) (B 0 57 (P 0x5f5950) (B 0 60 (P 0x625c53) (B 0 84 (P 0x75726f6b) (B 0 99 (P 0x48423a39) D)))))))]

theorem checkHp1_m3_14_119 : checkKAll (-3) (130) 14 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 119)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_119 = true := by rfl

def t_m3_14_120_0 : CertTree := (B 0x534d474443413e3d3a383432302f2e28 29 (P 0x4b3c) (B 0x3c 47 D (P 0x4e)))
theorem ct_m3_14_120_0 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 24 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_0 = true := by rfl
def t_m3_14_120_1 : CertTree := (B 0xa45a302d28 47 (P 0x6c5d4843c1bcb8ad544e453c) (B 0x4e 42 (P 0x655d594f403c3a3432) (B 0 57 (P 0x70adac6e51bb50b8b374686559) (B 0 60 (P 0x6fadac7151bb5346b8b37768) (B 0 74 (P 0x8f8d716f695d56443c) (B 0 24 (P 0x7061605d53473c3a3734) (B 0x372e 35 (P 0x51bbb3ac9891615d524f3d33) (B 0 95 (P 0x52adac51504d463d3c3a34) (B 0x43bc9d7061463d 54 (P 0x714d34) (B 0 80 (P 0x493e34) (B 0x71 84 (B 0x60 50 (B 0 77 (P 0x5f) (B 0 99 (K 0) (P 0x42))) (P 0x75)) (P 0xa660))))))))))))
theorem ct_m3_14_120_1 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 29 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_1 = true := by rfl
def t_m3_14_120_2 : CertTree := (B 0x4b403633 99 (B 0x4845302b 24 (P 0x473e3a) (P 0x3d3a)) (B 0x635448454230 24 (B 0x4c413e3a 47 (B 0x4e 80 (P 0x6f53) (P 0xb39c6f)) (P 0x62604e3c)) (B 0 42 (B 0xb8534c32 50 (P 0x724e3c) (B 0 84 (P 0x6160513f) (P 0x60514e3f))) (B 0 95 (B 0x504c37342f 47 (P 0x514e) (B 0x6a4e3c 57 (P 0x5f) (P 0x6c))) (B 0x34 47 (B 0x2d 84 (P 0x61605c4c3a) (P 0x6e605d5b4c3f3a)) (B 0x604e3c37 57 (B 0 77 (P 0x6c6a53) (P 0x4641)) (B 0 77 (P 0x4641) (B 0 60 (B 0 74 (P 0x5856) (P 0x4944)) (B 0 74 (P 0x4944) (B 0 50 (B 0 84 (P 0x6f514c3f3a) (P 0x5c514c3f3a)) (B 0 84 (P 0x615c514c3f3a) (P 0x736e4c3f3a))))))))))))
theorem ct_m3_14_120_2 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 32 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_2 = true := by rfl
def t_m3_14_120_3 : CertTree := (B 0x4b4833 24 (P 0x47433a) (B 0xa3a0523d 47 D (B 0x4e3c 42 (P 0x4337) (B 0 50 (P 0x43) (B 0 84 (P 0x433f) (B 0x9e66 54 (P 0xac9872) (B 0 80 (P 0x5d55) (B 0x58ad43 74 (B 0x5e 57 (P 0x46) (B 0 60 (B 0 95 (K 0) (P 0x34)) (P 0x57))) (P 0x6a5e)))))))))
theorem ct_m3_14_120_3 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 35 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_3 = true := by rfl
def t_m3_14_120_4 : CertTree := (B 0xa0595650403a 47 (P 0x4e42) (P 0x4e3c))
theorem ct_m3_14_120_4 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 42 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_4 = true := by rfl
def t_m3_14_120_5 : CertTree := (B 0x9a8c6f6ca7544e4b4542 35 (P 0x51) (B 0 84 (P 0x3f) (B 0 24 (B 0 54 (B 0 77 (P 0x43) (P 0x46)) (B 0 80 (P 0x43) (P 0x8b715d))) (B 0 54 (B 0 80 (B 0x715d 60 (P 0x77) (B 0 74 (P 0x49) (P 0x6a))) (P 0x43)) (B 0 80 (P 0x43) (P 0x8b715d))))))
theorem ct_m3_14_120_5 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 47 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_5 = true := by rfl
def t_m3_14_120_6 : CertTree := (P 0x4b48433f3c)
theorem ct_m3_14_120_6 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 50 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_6 = true := by rfl
def t_m3_14_120_7 : CertTree := (P 0x6c5f)
theorem ct_m3_14_120_7 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 57 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_14_120_7 = true := by rfl
def t_m3_14_120_8 : CertTree := (P 0x4b48433f3c)
theorem ct_m3_14_120_8 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 84 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_120_8 = true := by rfl
def t_m3_14_120_9 : CertTree := (B 0x3a 24 (P 0x4746433e3d) (B 0x4d3d 57 (P 0x906e6b68625c) (B 0 77 (P 0x63625c5a46) (B 0xad4e46 42 (P 0x4037) (B 0x5350 35 (P 0x665e5b4c) (B 0x5c5551 60 (B 0x6b 74 D (P 0x52)) (P 0x756b)))))))
theorem ct_m3_14_120_9 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 95 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_120_9 = true := by rfl
def t_m3_14_120_10 : CertTree := (P 0x5d51adac484533)
theorem ct_m3_14_120_10 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 99 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_120_10 = true := by rfl
def t_m3_14_120_11 : CertTree := (B 0x443e322e28 57 (B 0xb59f906eb296685c4d 77 D (P 0x6c)) (B 0 77 (P 0x726d633cbbb8b5aea29c5a) (B 0 29 (B 0xada6a1624d4b413a3430 60 (P 0x715c) (P 0x6b5c)) (B 0x4b33 95 (B 0xb84d46413c3430 42 (P 0x745c594a) (B 0xad53 80 (B 0x8470 54 (P 0x4c) (P 0x5b)) (P 0x9370))) (B 0x623d34 47 (P 0x93746d4eb34642) (B 0x4e463c 35 (P 0x5c55423a2d) (B 0x3a 54 (P 0x605c564d) (B 0x584d 80 (P 0x524c4342) (B 0x43 99 (P 0x5230) (B 0 32 (B 0x45362d 42 (P 0x37) (P 0x41)) (B 0x2d 42 (P 0x484037) (B 0 60 (B 0x5c53 74 D (P 0x60)) (B 0x5c 74 (B 0x57 50 (B 0 84 (K 0) (P 0x3f)) (P 0x49)) (P 0x6057))))))))))))))
theorem ct_m3_14_120_11 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 110 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_120_11 = true := by rfl
def t_m3_14_120_12 : CertTree := (B 0x3b35302d2928 24 (P 0x574d47443e3a3834332f) (B 0x4438 32 (P 0x4845423f3c3a363433) (B 0 47 (P 0x514b4a453c37) (B 0x4e 42 (P 0x574948bcb56e5f504a40) (B 0x4b4a 57 (P 0x98726e685f5350) (P 0x6251b359))))))
theorem ct_m3_14_120_12 : checkOneKTree (-3) (131) 14 120 0x1804008801124001244840921024000 0x1000000000000000000000000004000 0x4a0190c325860a4c908964200000 119 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_14_120_12 = true := by rfl
def hp1Cert_m3_14_120 : List CertTree := [t_m3_14_120_0,t_m3_14_120_1,t_m3_14_120_2,t_m3_14_120_3,t_m3_14_120_4,t_m3_14_120_5,t_m3_14_120_6,t_m3_14_120_7,t_m3_14_120_8,t_m3_14_120_9,t_m3_14_120_10,t_m3_14_120_11,t_m3_14_120_12]

theorem checkHp1_m3_14_120 : checkKAll (-3) (131) 14 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 120)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_14_120 = true := by
  have hPc : (Nat.land 0x1804008801124001244840921024020 (rangeMask 14 120)) = 0x1804008801124001244840921024000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000000004000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 120)) (-3))))) = 0x4a0190c325860a4c908964200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m3_14_120
  refine checkKAll_of_dirs (cs1 := [t_m3_14_120_8,t_m3_14_120_9,t_m3_14_120_10,t_m3_14_120_11,t_m3_14_120_12]) (aBits := [17,24,29,32,35,42,47,50,54,57,60]) (bBits := [74,77,80,84,95,99,110,119]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m3_14_120_0 ?_; refine checkKDirList_cons_tree ct_m3_14_120_1 ?_; refine checkKDirList_cons_tree ct_m3_14_120_2 ?_; refine checkKDirList_cons_tree ct_m3_14_120_3 ?_; refine checkKDirList_cons_tree ct_m3_14_120_4 ?_; refine checkKDirList_cons_tree ct_m3_14_120_5 ?_; refine checkKDirList_cons_tree ct_m3_14_120_6 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m3_14_120_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m3_14_120_8 ?_; refine checkKDirList_cons_tree ct_m3_14_120_9 ?_; refine checkKDirList_cons_tree ct_m3_14_120_10 ?_; refine checkKDirList_cons_tree ct_m3_14_120_11 ?_; refine checkKDirList_cons_tree ct_m3_14_120_12 ?_; rfl

def hp0Cert_m3_14 : List (List CertTree) := [hp1Cert_m3_14_24,hp1Cert_m3_14_29,hp1Cert_m3_14_32,hp1Cert_m3_14_35,hp1Cert_m3_14_42,hp1Cert_m3_14_47,hp1Cert_m3_14_50,hp1Cert_m3_14_54,hp1Cert_m3_14_57,hp1Cert_m3_14_60,hp1Cert_m3_14_74,hp1Cert_m3_14_77,hp1Cert_m3_14_80,hp1Cert_m3_14_84,hp1Cert_m3_14_95,hp1Cert_m3_14_99,hp1Cert_m3_14_110,hp1Cert_m3_14_119,hp1Cert_m3_14_120]

theorem checkHp0_m3_14 : checkHp0Cert (-3) 0x1804008801124001244840921024020 14 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [17,24,29,32,35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_14 = true := by
  unfold hp0Cert_m3_14
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_14_120 ?_
  rfl

def hp1Cert_m3_17_29 : List CertTree :=
[]

theorem checkHp1_m3_17_29 : checkKAll (-3) (43) 17 29 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 29)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 29)) (peelOutside (43) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 29)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_29 = true := by rfl

def hp1Cert_m3_17_32 : List CertTree :=
[]

theorem checkHp1_m3_17_32 : checkKAll (-3) (46) 17 32 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 32)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (peelOutside (46) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_32 = true := by rfl

def hp1Cert_m3_17_35 : List CertTree :=
[(P 0x736b69)]

theorem checkHp1_m3_17_35 : checkKAll (-3) (49) 17 35 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 35)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 35)) (peelOutside (49) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 35)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_35 = true := by rfl

def hp1Cert_m3_17_42 : List CertTree :=
[(P 0x625f5a),(P 0x605e),(P 0x6664635b5a)]

theorem checkHp1_m3_17_42 : checkKAll (-3) (56) 17 42 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 42)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_42 = true := by rfl

def hp1Cert_m3_17_47 : List CertTree :=
[(P 0x65645f5a5554)]

theorem checkHp1_m3_17_47 : checkKAll (-3) (61) 17 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 47)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_47 = true := by rfl

def hp1Cert_m3_17_50 : List CertTree :=
[(B 0x6f6c6965645c 29 D (P 0x61))]

theorem checkHp1_m3_17_50 : checkKAll (-3) (64) 17 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 50)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_50 = true := by rfl

def hp1Cert_m3_17_54 : List CertTree :=
[(P 0x5c5b58534e),(P 0x66),(P 0x6d67666160),(P 0x6961),(P 0x66),(B 0x75716d6a6866635f554e 42 D D),(P 0x66)]

theorem checkHp1_m3_17_54 : checkKAll (-3) (68) 17 54 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 54)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_54 = true := by rfl

def hp1Cert_m3_17_57 : List CertTree :=
[(P 0x6753),(P 0x696463605e5a5855),(P 0x696463605e5d5a5855),(P 0x8983756e69645d5a55)]

theorem checkHp1_m3_17_57 : checkKAll (-3) (71) 17 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 57)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_57 = true := by rfl

def hp1Cert_m3_17_60 : List CertTree :=
[(P 0x4d48),(P 0x63605b5a5857555452),(P 0x6a605d5b5a5857555452),(P 0x67645d5a57555452),(B 0x5a48 50 (P 0x49) (B 0x619a847e726c6660 29 (P 0x4b) (P 0x85826f67)))]

theorem checkHp1_m3_17_60 : checkKAll (-3) (74) 17 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 60)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_60 = true := by rfl

def hp1Cert_m3_17_74 : List CertTree :=
[(B 0x70685654514f4d 35 D (B 0x5e4c 47 (P 0x5855) (P 0x6455))),(B 0x685e5654514d4c 42 (P 0x53) D),(B 0x68615e5654514d 42 (P 0x53) D),(P 0x615b56544f4e4d4c),(B 0x9761605f5d564e4d46 42 D D),(P 0x5c5a554d484644)]

theorem checkHp1_m3_17_74 : checkKAll (-3) (88) 17 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 74)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 74)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_74 = true := by rfl

def hp1Cert_m3_17_77 : List CertTree :=
[(B 0x625f5554 50 (P 0x6d) (P 0x6e)),(P 0x5b),(B 0x535141 57 (P 0x876c695b5a58554b45) (B 0x6345 50 (P 0x5e5855524f4c) (B 0x776a584c 47 (B 0x736c554f 42 (P 0x5e504a) (B 0 60 (P 0x574842) D)) (P 0x734ea96d5e554f)))),(P 0x6d6a655e5b5453514c4a),(B 0x716f5f58555451504e 47 (P 0x684f4c) (B 0x4f 50 (P 0x524c) (K 0x4c))),(P 0x5c5b534f),(P 0x595855534b4946)]

theorem checkHp1_m3_17_77 : checkKAll (-3) (91) 17 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 77)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_77 = true := by rfl

def hp1Cert_m3_17_80 : List CertTree :=
[(P 0x4f4e474643403e),(P 0x56555447464340),(B 0x68473e3634 32 (P 0x3a) (B 0x5b5554 60 (P 0x5c5a3f) (B 0x463f 42 (P 0x6c655144) (B 0x65 24 (P 0x4d32) D))))]

theorem checkHp1_m3_17_80 : checkKAll (-3) (94) 17 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 80)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_80 = true := by rfl

def hp1Cert_m3_17_84 : List CertTree :=
[(B 0x975f55534e4d483e3d 50 (P 0x8975) (P 0x6e)),(B 0x61544e48 60 (P 0x8a77706c695d) (P 0x94645d52)),(B 0x544c454340 24 (P 0xa963625e5c4f4d) (B 0x5e46 42 (P 0x5349) (B 0x49 57 (P 0x4b48) (B 0x63 50 (P 0x52) (B 0x51 60 (P 0x69605b5748) (P 0x6d605b5748)))))),(B 0x6663544543 24 (P 0x737270625e5c4c46) (P 0x8e706b5e46)),(P 0x59575443),(P 0x88716a64605e5d585754514e48),(P 0x5249),(B 0x716f6b6a64605f5e5d57544e 24 (P 0x63) (P 0x4c)),(P 0x5d5a575554514b43),(B 0x777057544342 24 (P 0x6d6c69625c534f4d47) (B 0x8a6c6b46 50 (P 0x6d695d52) (P 0xa39e605248))),(B 0xb5684d4437 29 (P 0x3c33) (B 0x46 57 (P 0x5956554b) (B 0x62 42 (P 0x534f4a) (B 0x54aaa09974 60 (B 0x7769655a5748 32 (B 0x4c49 47 D (P 0x6d)) (P 0x60493f)) (P 0x69655748))))),(B 0xa3534f4a45403a 32 (P 0x756d6665635e54) (B 0x54463f 60 (P 0x716e6c625548) (B 0x9462 35 (P 0x706a665e5742) (B 0x5742 50 (P 0x6c6661) (P 0x756e66))))),(B 0x3e3430 32 (P 0x57474536) (B 0x55544e 42 (P 0x57a8a7594a40) (B 0x4740 35 (P 0x5739) (B 0x5743 57 (P 0x5d5c595046423f) (B 0x5bb2937442 50 (B 0x6d4948 54 (P 0x6aa3665045) (P 0x67665045)) (P 0xa96d6648))))))]

theorem checkHp1_m3_17_84 : checkKAll (-3) (98) 17 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 84)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_84 = true := by rfl

def hp1Cert_m3_17_95 : List CertTree :=
[(B 0x4e4d44 80 (P 0x545350) (B 0x5c50 32 (P 0x54) (B 0x555449 35 D (B 0 84 (P 0x5745) (B 0x45 57 (B 0x62 29 (B 0 42 D (B 0 47 D (B 0 50 (B 0 74 (P 0x4f) (B 0 77 D (X 0 LeafCert.inExtraK0))) (P 0x67)))) (P 0x46)) (P 0x60)))))),(B 0x504e4d 74 (P 0x4f) (B 0x706152 80 D (B 0x5549 35 D (B 0 42 (P 0x53) (B 0 60 (P 0x5d) D))))),(B 0x504e4d 47 (P 0x55) (B 0x9a64 50 (P 0x5e) (P 0x73))),(B 0x514e4d 50 D (P 0x6d58)),(P 0x51),(B 0x6c4d403d 60 (P 0x473f) D),(B 0x4d40 60 (P 0x473f) D),(P 0x4740),(B 0x68614d38373634 42 (P 0x51504f35) (B 0x5e51 60 (P 0x5a4f473f) D)),(P 0x5b514e4d4c),(B 0x504e4d 47 (P 0x55) (B 0x9a64 50 D (P 0x6a))),(B 0x4d383734302f 32 (P 0x36) (B 0x544e 35 (P 0x39) (B 0x7557 57 (P 0x5c4844413f) (P 0x5c504842))))]

theorem checkHp1_m3_17_95 : checkKAll (-3) (109) 17 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 95)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 95)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_95 = true := by rfl

def hp1Cert_m3_17_99 : List CertTree :=
[(B 0x4e4644403f3e3a39 80 (P 0x6b535049) (B 0x5f5549 32 D (B 0 84 D (B 0x5145 50 (P 0x57) (P 0x6e))))),(B 0x4e464342403f39 80 (P 0xa6976b645f5c5550) (B 0x5549 60 (P 0x6864615d) (B 0x645d 84 (P 0x514c) (B 0x5145 47 (P 0x54) (B 0x54 50 (P 0x57) (P 0x67)))))),(B 0x544f484542403f3d 47 (P 0x63605e51) (B 0x636057514e 50 D (B 0x4c 77 D (P 0x67)))),(B 0x60544f484542403f 47 (P 0x4946) (B 0xa3634e 42 (P 0x745f) (B 0 50 (P 0x51) (B 0 54 (P 0x5d) (B 0 77 (P 0x706a46) (P 0x6d6a46)))))),(P 0x69654f4c),(P 0x6c5f54514e),(P 0x5c4e),(P 0x624f4c),(B 0xa36248 50 (P 0x6754514e) (B 0x6551 57 (P 0x57) (P 0x836e))),(P 0x5c51504e),(B 0x544845403f 47 (P 0x9e8f6f6e6d664e) (B 0x4e 50 (P 0x6e61605c) (B 0 54 (P 0x63625d) (B 0 57 (P 0x6f635a) (B 0 77 (P 0x6c67604c46) (P 0x94918f6e6746)))))),(B 0x4e403f3836 35 (P 0x4d) (B 0x48 29 (P 0x6b5c4d4642) (P 0x6b5c55514d4642)))]

theorem checkHp1_m3_17_99 : checkKAll (-3) (113) 17 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 99)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_99 = true := by rfl

def hp1Cert_m3_17_110 : List CertTree :=
[(B 0x4e403f3e 42 (B 0x534441 57 (P 0x504c45) (B 0xa274 29 (P 0x5d52) (B 0x46 47 D (B 0 50 D (B 0 54 D (B 0 60 (P 0x6c) (B 0 74 (P 0x70) (P 0x65)))))))) (B 0x44 95 (P 0x4daaa3535041) (B 0x4d41 32 (P 0xaa9b6053) (B 0x3a 74 (P 0x9b5e534f) (B 0 60 (P 0x696556) (B 0 29 (P 0x6c62615d5c5243) (B 0x4637 99 (P 0x9c5c55514236) (B 0x36 35 (P 0x4c4945) (B 0x3d 84 (B 0x5145 50 (B 0 54 (P 0x63) (B 0 57 (P 0x60) (B 0 77 (K 0) (P 0x4c)))) (P 0x7566)) (B 0x545145 47 (P 0x6e) (B 0 50 (B 0 54 (P 0x60) (B 0 57 (B 0 77 (K 0) (P 0x4c)) (P 0x60))) (P 0x6e)))))))))))),(B 0x524e4d4341403f3e 95 (P 0x5549) (B 0x463a 74 (P 0x734f) (B 0x61 80 (B 0x55 35 D (P 0x3d)) (P 0x946455)))),(B 0x49 42 (P 0x50) (B 0 47 D (B 0 80 D (P 0xa36455)))),(B 0x634f4544403f3e3d 74 (P 0x615e) (B 0xa35e 77 (P 0x5b) (P 0x736d))),(B 0xb54e44413f3e36302b 84 (P 0x422a) (P 0x695f46b89f5351)),(B 0x44413f3e363230 60 (P 0x533b) D),(B 0x6d66585244413f3e3d3632 32 (P 0x4c463a37) (P 0x403a37)),(P 0x61585244413f3e3d3632),(B 0x44413f3e363230 60 (P 0x533b) D),(P 0x4d),(B 0 42 (P 0x50) (B 0 47 D (B 0 80 D (B 0x6455 50 (P 0x4c) (P 0x6a67))))),(B 0x4e4d41403f3e 29 (P 0x5c524342) (P 0x5c5551464237))]

theorem checkHp1_m3_17_110 : checkKAll (-3) (124) 17 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 110)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_110 = true := by rfl

def hp1Cert_m3_17_119 : List CertTree :=
[(B 0x47443f3b 110 (P 0x614d3a) (B 0x53463a 29 (P 0x5d3d) (P 0x513d))),(P 0x4c4644403f),(B 0x403b383736312e 77 (P 0x5b4643) (B 0x46 47 (P 0xa35e544e4a453d3a) (B 0x4f4e3a 42 (P 0x4c4a35) (B 0x35 57 (P 0x5b5344) (B 0x5944 95 (P 0x4c) (P 0x946734)))))),(B 0x403b38373631 47 D (B 0x4f3a 57 (P 0x5a5944) (B 0x5944 50 (P 0x4c4a3d) (B 0x673d 54 (P 0x4641) (B 0 60 (P 0x5c47) (B 0 42 (P 0x694a35) (B 0x4a35 77 (P 0x5b5843) (P 0xa96d)))))))),(P 0x69534c4a45403b383736),(P 0x4f4a45403d3b),(P 0x4c4a4540),(P 0x4645),(P 0x4a4540),(B 0x4d45403b383736 50 D (P 0x4c3d)),(B 0x4c4845403b38373631 57 (P 0x5a5744) (P 0x59544f4a44)),(B 0x443f3b 32 (B 0x4643403d 50 D (P 0x52)) (P 0x6140))]

theorem checkHp1_m3_17_119 : checkKAll (-3) (133) 17 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 119)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 119)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_119 = true := by rfl

def hp1Cert_m3_17_120 : List CertTree :=
[(B 0x4d43403e3d 29 (P 0x5d5a3f3c) (B 0x463c 50 D (P 0x51))),(B 0x5d5a524b43403f3c3736 84 (P 0x6b54) (P 0xa354)),(B 0x4b4342403f3c3a 47 (P 0x514946) (P 0x514e46)),(B 0x4b40363431 99 (P 0xa94f4c48453d33) (B 0x634533 84 (P 0x8e75726b665e54) (B 0x42 47 (P 0x71605e513f3c) (B 0xb54e3c 74 (P 0x5e574c) (B 0x4c 77 (P 0x9474736d) (P 0xa973)))))),(B 0x535045403d3a 50 (P 0x513f3c) (P 0x513f)),(B 0x6f5845403f3d 84 (P 0x6642) (B 0x42 74 (P 0x5756) (P 0x4c))),(B 0x726f4540 54 (P 0x43) (P 0x60)),(P 0x45),(P 0x58),(P 0x665e5445),(B 0x535045403d3a 50 (P 0x513f3c) (P 0x513f)),(P 0x4b4845403d3a3634),(B 0x44403e3d3632312b 99 (P 0x4d484533) (B 0x4533 54 (P 0x906b4d) (B 0 74 (P 0x6957) (B 0 84 (P 0x6154) (B 0 32 (B 0x42413f3c 42 (B 0 47 D (B 0 50 D (B 0 60 (P 0x65) (B 0 77 D (B 0 80 D (B 0 57 (P 0x58) (B 0 95 (X 0 LeafCert.inExtraK0) (P 0x62)))))))) (P 0x53)) (B 0x2d 47 (P 0x60514e3f) (B 0xa34e 50 (B 0x723f 35 (P 0x3a30) (B 0x513c30 29 D (B 0 42 (P 0x41) (B 0 57 (P 0x50) (B 0 60 (B 0 77 (B 0 95 D (X 0 LeafCert.inExtraK0)) (P 0x5a)) (P 0x53)))))) (P 0x60513f)))))))),(B 0x483b36343320 35 (B 0xab4b423f 57 (P 0x6e) (P 0x59)) (P 0x5742))]

theorem checkHp1_m3_17_120 : checkKAll (-3) (134) 17 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 17 120)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_17_120 = true := by rfl

def hp0Cert_m3_17 : List (List CertTree) := [hp1Cert_m3_17_29,hp1Cert_m3_17_32,hp1Cert_m3_17_35,hp1Cert_m3_17_42,hp1Cert_m3_17_47,hp1Cert_m3_17_50,hp1Cert_m3_17_54,hp1Cert_m3_17_57,hp1Cert_m3_17_60,hp1Cert_m3_17_74,hp1Cert_m3_17_77,hp1Cert_m3_17_80,hp1Cert_m3_17_84,hp1Cert_m3_17_95,hp1Cert_m3_17_99,hp1Cert_m3_17_110,hp1Cert_m3_17_119,hp1Cert_m3_17_120]

theorem checkHp0_m3_17 : checkHp0Cert (-3) 0x1804008801124001244840921024020 17 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [24,29,32,35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_17 = true := by
  unfold hp0Cert_m3_17
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_17_120 ?_
  rfl

def hp1Cert_m3_24_29 : List CertTree :=
[]

theorem checkHp1_m3_24_29 : checkKAll (-3) (50) 24 29 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 29)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_29 = true := by rfl

def hp1Cert_m3_24_32 : List CertTree :=
[]

theorem checkHp1_m3_24_32 : checkKAll (-3) (53) 24 32 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 32)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_32 = true := by rfl

def hp1Cert_m3_24_35 : List CertTree :=
[]

theorem checkHp1_m3_24_35 : checkKAll (-3) (56) 24 35 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 35)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_35 = true := by rfl

def hp1Cert_m3_24_47 : List CertTree :=
[]

theorem checkHp1_m3_24_47 : checkKAll (-3) (68) 24 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 47)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_47 = true := by rfl

def hp1Cert_m3_24_50 : List CertTree :=
[]

theorem checkHp1_m3_24_50 : checkKAll (-3) (71) 24 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 50)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_50 = true := by rfl

def hp1Cert_m3_24_57 : List CertTree :=
[]

theorem checkHp1_m3_24_57 : checkKAll (-3) (78) 24 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 57)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (peelOutside (78) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_57 = true := by rfl

def hp1Cert_m3_24_60 : List CertTree :=
[(P 0x6b6462)]

theorem checkHp1_m3_24_60 : checkKAll (-3) (81) 24 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_60 = true := by rfl

def hp1Cert_m3_24_74 : List CertTree :=
[(B 0x625d5c565553 50 (P 0x65) (P 0x7067)),(P 0x5d5c5856),(P 0x63625c),(P 0x6c5f5d5c5352),(P 0x5756),(P 0x6e6c),(P 0x625e5c)]

theorem checkHp1_m3_24_74 : checkKAll (-3) (95) 24 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 74)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_74 = true := by rfl

def hp1Cert_m3_24_77 : List CertTree :=
[(P 0x62605d5c5b),(P 0x5f5c),(P 0x8374716b6965625f5c534f4d4c4a)]

theorem checkHp1_m3_24_77 : checkKAll (-3) (98) 24 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 77)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_77 = true := by rfl

def hp1Cert_m3_24_80 : List CertTree :=
[(B 0x5d5c5a55535150 60 (P 0x5b) (P 0x7560)),(P 0x6e6d625f5e5c59534d4c),(P 0x5c),(B 0x8d77716b68655f5c53504d4746433d3a3837 42 (P 0x746e5a49) (B 0x4940 60 (P 0x4b) (P 0x6961)))]

theorem checkHp1_m3_24_80 : checkKAll (-3) (101) 24 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 80)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_80 = true := by rfl

def hp1Cert_m3_24_84 : List CertTree :=
[(B 0x605d5c5554 74 (P 0x5653) (P 0x625b)),(P 0x5f585755),(P 0x5c58),(P 0x8f625f5c5855)]

theorem checkHp1_m3_24_84 : checkKAll (-3) (105) 24 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 84)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_84 = true := by rfl

def hp1Cert_m3_24_95 : List CertTree :=
[(B 0xa95d5a4b494442413e 54 (P 0x997562) (B 0 74 (P 0x756256) (B 0x4d 84 (P 0x615c52a8605148) (B 0x51 60 (P 0x716f6b6260) (B 0xa8936b60 80 D (B 0x55 35 (P 0x4c) (B 0 42 D (B 0 47 D (B 0 50 (P 0x5b) (B 0 57 (B 0 77 D (X 0 LeafCert.inExtraK0)) (P 0x62))))))))))),(B 0x9a5d4e4d 47 D (B 0x938f63 54 (P 0x756a) (P 0x5f))),(P 0x936663605755514d),(B 0x74655f5c53504d4a4744413e3d38 60 (P 0x716e6c5d5a46) (P 0x6c5a49)),(P 0x4b47),(B 0x5350413e3d 47 (P 0x4f4e3c) (B 0x8677684f 60 (P 0x5c) (B 0x71706f 50 (P 0x52) (P 0x5b)))),(P 0x716d917465625f53504f4d4c4a47413e3d3a38),(B 0x53504744413d38 47 (P 0xa06463544e3c) (B 0 57 (P 0x68635d554b) (B 0 54 (B 0x715fa2756b5c56554e 42 (P 0x49) (B 0 50 (P 0x64) (B 0 35 (P 0x51) (P 0x60)))) (B 0xa955 74 (P 0x696861524d433a) (B 0x625d4d3a 60 (P 0x6b6a605c5b49) (B 0x7190756b5c5b 50 (P 0x65) (P 0x61))))))),(B 0x605755514d 50 (P 0x755b58) (P 0x72665b))]

theorem checkHp1_m3_24_95 : checkKAll (-3) (116) 24 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 95)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 95)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_95 = true := by rfl

def hp1Cert_m3_24_99 : List CertTree :=
[(P 0x625d5c5a4d4947464544),(P 0x906055514d49484746),(P 0x5c5855514d49),(B 0x4d4744 32 (P 0x63605c55514948464542) (B 0x5c4945 80 D (P 0x6b5550)))]

theorem checkHp1_m3_24_99 : checkKAll (-3) (120) 24 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 99)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_99 = true := by rfl

def t_m3_24_110_0 : CertTree := (B 0x5d5c5a524d4b47433e3c3a38 95 D (B 0x4641 42 D (P 0x6244)))
theorem ct_m3_24_110_0 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 29 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_0 = true := by rfl
def t_m3_24_110_1 : CertTree := (B 0xa95d4e473f3e 47 (P 0x726f54) (B 0 57 (P 0x5f5ca29a8d8a74) (B 0 60 (P 0x776c68) (B 0 74 (P 0x6256) (B 0 42 (P 0x655453) (P 0x9c9b6f44))))))
theorem ct_m3_24_110_1 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 32 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_1 = true := by rfl
def t_m3_24_110_2 : CertTree := (B 0x60514f484746423e 47 (P 0x63575549) (B 0x97634d49 95 D (P 0x5c41)))
theorem ct_m3_24_110_2 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 35 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_2 = true := by rfl
def t_m3_24_110_3 : CertTree := (B 0x5c56504d474441403e38322f2e 35 (P 0x423a) (B 0 47 (P 0x3c30) (B 0 54 (P 0x63625f53) (B 0 80 (P 0x746e6a64625f494643) (B 0x5f 57 (P 0x625d53) (B 0 77 (P 0x5a58534f4c3a) (B 0x86746e625853463a 50 D (B 0 60 (B 0 74 (P 0x6f) (P 0x3d)) (P 0x5d)))))))))
theorem ct_m3_24_110_3 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 42 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_3 = true := by rfl
def t_m3_24_110_4 : CertTree := (P 0x6f6c645d)
theorem ct_m3_24_110_4 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 47 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_4 = true := by rfl
def t_m3_24_110_5 : CertTree := (P 0x4d)
theorem ct_m3_24_110_5 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 50 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_5 = true := by rfl
def t_m3_24_110_6 : CertTree := (B 0x8975716b5f5c504d47464443413e38 50 (P 0x6f6255) (P 0x51))
theorem ct_m3_24_110_6 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 54 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_6 = true := by rfl
def t_m3_24_110_7 : CertTree := (P 0x5a4f4e4d4744413e)
theorem ct_m3_24_110_7 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 57 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_7 = true := by rfl
def t_m3_24_110_8 : CertTree := (P 0x4b474644413e)
theorem ct_m3_24_110_8 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 60 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) false t_m3_24_110_8 = true := by rfl
def t_m3_24_110_9 : CertTree := (P 0x4b4644413e)
theorem ct_m3_24_110_9 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 74 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_24_110_9 = true := by rfl
def t_m3_24_110_10 : CertTree := (P 0x5a4f4e4d4744413e)
theorem ct_m3_24_110_10 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 77 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_24_110_10 = true := by rfl
def t_m3_24_110_11 : CertTree := (B 0x8975716b5f5c504d47464443413e38 50 (P 0x6f6255) (P 0x51))
theorem ct_m3_24_110_11 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 80 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_24_110_11 = true := by rfl
def t_m3_24_110_12 : CertTree := (P 0x4d)
theorem ct_m3_24_110_12 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 84 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_24_110_12 = true := by rfl
def t_m3_24_110_13 : CertTree := (B 0x4744413e3834322e29 47 (P 0x544530) (B 0 42 (B 0x5650402b 35 (P 0x4f49) (B 0 54 (P 0x635f534d) (B 0 80 (P 0x74716e6b6a625f534d37) (B 0x936b 77 (P 0xb88d74655f534d4c) (B 0x49 57 (P 0x4e4d3a) (P 0x605853a9746e5f3a)))))) (B 0x502b 57 (B 0x55a95d53 77 (P 0x6b6a5e5b) (P 0x5e4f)) (B 0 77 (P 0x5e55534f4e3a) (B 0x3a 60 (B 0x55a95a53 74 (P 0x7061) (P 0x6152)) (B 0 74 (P 0x615553524b) (B 0 35 (B 0x3d 84 (B 0x5b4d4c 50 (P 0x5133) (B 0 54 (B 0 80 (P 0xa99e9a8b7e73) (P 0x6055ad8d6f64)) (B 0x60 80 (P 0x55534237) (K 0x9e917164)))) (B 0x42 50 (B 0x916d5b4d4c 54 (P 0x8f64) (B 0x60 80 (P 0x5546) (P 0x37))) (P 0x5755535133))) (B 0 84 (B 0x6a675b57423d 50 (P 0x60) (P 0x51)) (B 0 50 (P 0x514d4c4833) (B 0 54 (B 0x4d 80 (P 0xb8a99c9a8d756f6b5b4c) (P 0x6f66625b55514c)) (B 0x60 80 (P 0x6664625b554d) (P 0x75716b6a64625b55))))))))))))
theorem ct_m3_24_110_13 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 95 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_24_110_13 = true := by rfl
def t_m3_24_110_14 : CertTree := (B 0x6051484746423e 50 (B 0x976357554d49 84 D (P 0x66)) (P 0x5ca29a6657))
theorem ct_m3_24_110_14 : checkOneKTree (-3) (131) 24 110 0x4008801124001244840921000000 0x4000000000000000000001000000 0x30020190c325860a4c908964024000 99 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) true t_m3_24_110_14 = true := by rfl
def hp1Cert_m3_24_110 : List CertTree := [t_m3_24_110_0,t_m3_24_110_1,t_m3_24_110_2,t_m3_24_110_3,t_m3_24_110_4,t_m3_24_110_5,t_m3_24_110_6,t_m3_24_110_7,t_m3_24_110_8,t_m3_24_110_9,t_m3_24_110_10,t_m3_24_110_11,t_m3_24_110_12,t_m3_24_110_13,t_m3_24_110_14]

theorem checkHp1_m3_24_110 : checkKAll (-3) (131) 24 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 110)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_110 = true := by
  have hPc : (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 110)) = 0x4008801124001244840921000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) = 0x4000000000000000000001000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (-3))))) = 0x30020190c325860a4c908964024000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m3_24_110
  refine checkKAll_of_dirs (cs1 := [t_m3_24_110_9,t_m3_24_110_10,t_m3_24_110_11,t_m3_24_110_12,t_m3_24_110_13,t_m3_24_110_14]) (aBits := [29,32,35,42,47,50,54,57,60]) (bBits := [74,77,80,84,95,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m3_24_110_0 ?_; refine checkKDirList_cons_tree ct_m3_24_110_1 ?_; refine checkKDirList_cons_tree ct_m3_24_110_2 ?_; refine checkKDirList_cons_tree ct_m3_24_110_3 ?_; refine checkKDirList_cons_tree ct_m3_24_110_4 ?_; refine checkKDirList_cons_tree ct_m3_24_110_5 ?_; refine checkKDirList_cons_tree ct_m3_24_110_6 ?_; refine checkKDirList_cons_tree ct_m3_24_110_7 ?_; refine checkKDirList_cons_tree ct_m3_24_110_8 ?_; rfl
  · refine checkKDirList_cons_tree ct_m3_24_110_9 ?_; refine checkKDirList_cons_tree ct_m3_24_110_10 ?_; refine checkKDirList_cons_tree ct_m3_24_110_11 ?_; refine checkKDirList_cons_tree ct_m3_24_110_12 ?_; refine checkKDirList_cons_tree ct_m3_24_110_13 ?_; refine checkKDirList_cons_tree ct_m3_24_110_14 ?_; rfl

def hp1Cert_m3_24_119 : List CertTree :=
[(B 0x4b3c3b3533312f2a 110 (P 0x5d4d49474442413e) (B 0x46422e29 54 (B 0x9e533e 50 (P 0x3a37) (B 0x65 74 (P 0x615e4d) (P 0x524d))) (P 0x9c753e))),(P 0x4c),(P 0x4d48474644),(B 0x403b35 95 (P 0x595653504d4a4744413e38) (B 0x3d38 57 (P 0x6865625f595646413e) (B 0x594641 74 (P 0x5f5e4f4d4a) (B 0x4d 50 (P 0x3f3e3a37) (B 0x52 77 (P 0x554a47) (B 0x4f4a 99 (P 0x483934) (P 0x827234))))))),(P 0x4e4c49463d3c3b),(B 0x654641 60 (P 0x68626149) (P 0x8e8980716b6244)),(P 0x6765625e494644),(P 0x948f6968615c4946),(P 0x49),(P 0x66514c494846),(B 0x4946b253503b 77 (P 0x63554d4a) (B 0x64554f4c4a 50 (P 0x3a) (P 0x67))),(P 0x48463d3b3935),(B 0x4d4744413e3b38353432312f 57 (P 0x625c59534a43) (B 0x59 42 (B 0x534a4037 54 (P 0x5643) (B 0x56 95 (P 0x50463d) (B 0x46 60 (B 0x49 74 (P 0x65) (P 0x73)) (P 0x625c)))) (P 0x8e6b55534a4637)))]

theorem checkHp1_m3_24_119 : checkKAll (-3) (140) 24 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 119)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 119)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_119 = true := by rfl

def hp1Cert_m3_24_120 : List CertTree :=
[(P 0x5d4d4b4744433e3d),(P 0x4d47464443),(B 0x4d47464443 35 (P 0x42) (B 0 42 (P 0x49) (B 0 47 (B 0 80 D (P 0x6f)) (P 0x4e)))),(B 0x47443e3a 57 D (P 0x59))]

theorem checkHp1_m3_24_120 : checkKAll (-3) (141) 24 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 24 120)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 120)) (peelOutside (141) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_24_120 = true := by rfl

def hp0Cert_m3_24 : List (List CertTree) := [hp1Cert_m3_24_29,hp1Cert_m3_24_32,hp1Cert_m3_24_35,hp1Cert_m3_24_47,hp1Cert_m3_24_50,hp1Cert_m3_24_57,hp1Cert_m3_24_60,hp1Cert_m3_24_74,hp1Cert_m3_24_77,hp1Cert_m3_24_80,hp1Cert_m3_24_84,hp1Cert_m3_24_95,hp1Cert_m3_24_99,hp1Cert_m3_24_110,hp1Cert_m3_24_119,hp1Cert_m3_24_120]

theorem checkHp0_m3_24 : checkHp0Cert (-3) 0x1804008801124001244840921024020 24 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [29,32,35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_24 = true := by
  unfold hp0Cert_m3_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_35 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_50 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_24_120 ?_
  rfl

end Gk04
