import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p15_17_24 : List CertTree :=
[]

theorem checkHp1_p15_17_24 : checkKAll (15) (56) 17 24 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 24)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_24 = true := by rfl

def hp1Cert_p15_17_29 : List CertTree :=
[(P 0x65)]

theorem checkHp1_p15_17_29 : checkKAll (15) (61) 17 29 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 29)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 29)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 29)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_29 = true := by rfl

def hp1Cert_p15_17_35 : List CertTree :=
[(P 0x7f7c757472706b66646160)]

theorem checkHp1_p15_17_35 : checkKAll (15) (67) 17 35 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 35)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 35)) (peelOutside (67) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 35)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_35 = true := by rfl

def hp1Cert_p15_17_39 : List CertTree :=
[]

theorem checkHp1_p15_17_39 : checkKAll (15) (71) 17 39 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 39)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_39 = true := by rfl

def hp1Cert_p15_17_42 : List CertTree :=
[(P 0x5f5a),(P 0x77726d6967665e),(P 0x71706d6c6b6966635a),(P 0x9791807e7d77726f6e6d6c66605a57)]

theorem checkHp1_p15_17_42 : checkKAll (15) (74) 17 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 42)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_42 = true := by rfl

def hp1Cert_p15_17_44 : List CertTree :=
[(P 0x998d7f7b6c988f766b625d5a52)]

theorem checkHp1_p15_17_44 : checkKAll (15) (76) 17 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 44)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_44 = true := by rfl

def hp1Cert_p15_17_50 : List CertTree :=
[(P 0x9f8b7e7c7b787773726e696665645c5a52),(B 0xaf94917b7a7876736e6461605c55 24 (P 0x50) (B 0x63 42 (P 0x6251) D))]

theorem checkHp1_p15_17_50 : checkKAll (15) (82) 17 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 50)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_50 = true := by rfl

def hp1Cert_p15_17_51 : List CertTree :=
[(P 0x716e6d6a5f5e5b5652),(P 0x5a),(B 0x78776952 35 (B 0x9d7a947d7b75725a 24 (P 0x8e7c71) (P 0x58)) (P 0x615a)),(B 0x908b7f7b7a786d64625b52 35 (P 0x73) (P 0x75)),(B 0x736e5c524c4b 39 (P 0x686463615f) (B 0x90807560 24 (P 0x65595450) (P 0x9694857d7465)))]

theorem checkHp1_p15_17_51 : checkKAll (15) (83) 17 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 51)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 51)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_51 = true := by rfl

def hp1Cert_p15_17_57 : List CertTree :=
[(P 0x716c504c4b),(P 0xa37f7b7a7372665a57524f),(P 0x777467665e5d5a575552),(B 0x77726d524c4b 24 (B 0x807b605f50 44 (B 0x76706f5d554e 50 (K 0) (P 0x49)) (P 0x4f)) D)]

theorem checkHp1_p15_17_57 : checkKAll (15) (89) 17 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 57)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_57 = true := by rfl

def hp1Cert_p15_17_59 : List CertTree :=
[(B 0x7767665f57 29 (P 0x6f6358) (P 0x6f6158)),(P 0x7f7e776d676663615c),(P 0x7c787774736e66645b535251),(B 0x987877746d65605c585453 35 (P 0x615b52) (P 0x6b635b))]

theorem checkHp1_p15_17_59 : checkKAll (15) (91) 17 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 59)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_59 = true := by rfl

def hp1Cert_p15_17_65 : List CertTree :=
[(B 0x6f665f5b5756524f4d49 42 (P 0x69675a53) D),(B 0x70afab7f7a736e66646361605f5b4d 42 (P 0x51) D),(P 0x5352),(B 0x7faf947c7b726663605f5e5b5855 42 (P 0x5351) D),(B 0x78716e605f5b56524d4b 42 (P 0x5a53) D),(B 0x77524d4c4846 51 (P 0x8e807c75938f786964605f51) (P 0x8e7c767197918d877b645f5851))]

theorem checkHp1_p15_17_65 : checkKAll (15) (97) 17 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 65)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_65 = true := by rfl

def hp1Cert_p15_17_66 : List CertTree :=
[(P 0x5f5e504f4c),(B 0x664e 39 (P 0x62605d5a544f4c) (B 0x67604f 24 (P 0xa3716f5f595350) (B 0x7b6f4c 42 (P 0x6b6965625d52) D))),(P 0x7d7875706b66616055),(P 0x6c656362605e5d585554),(P 0x726b6966645e5a5552),(B 0x7c706d67666362605e5d585554 42 (P 0x6a52) D),(B 0x7a766e66605e5c554c 24 (P 0x595450) (B 0x9e7d7361 42 (P 0x5a545251) D)),(B 0x7b7769665143 24 (B 0x6d55b55f5b595350 50 (B 0x736c5a4b 29 D (K 0)) (P 0x49)) D),(B 0x94746665605c53514c 42 (B 0x7169625a 35 D (P 0x63)) D),(B 0x665f4d433d3c 24 (P 0x695955544a4541) (B 0x6e56 42 (B 0xac776b695c5a5342 35 D (B 0x63 29 (P 0x5d) (B 0 39 (P 0x68) (B 0 44 (P 0x6c) (B 0 59 (P 0x58) (X 0 LeafCert.inExtraK0)))))) D))]

theorem checkHp1_p15_17_66 : checkKAll (15) (98) 17 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 66)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 66)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_66 = true := by rfl

def hp1Cert_p15_17_71 : List CertTree :=
[(P 0x66),(B 0x666459585755504c 42 (P 0x656356) D),(B 0x706b66595750 42 (P 0x6c69686156) D),(P 0x66),(P 0x66),(P 0x9773666463),(P 0x716b635f5955),(B 0x77686659585755504c 42 (P 0x656456) D),(B 0x676664605e5957 24 (P 0x56) (B 0x6e 29 D (P 0x76))),(B 0x666059514c47 35 (P 0x937861b29e7d7554) (B 0x7868544f 24 (P 0x5344) (B 0x50 39 (P 0x625e5553) (P 0x7d6e))))]

theorem checkHp1_p15_17_71 : checkKAll (15) (103) 17 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 71)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_71 = true := by rfl

def hp1Cert_p15_17_72 : List CertTree :=
[(P 0x66),(B 0x69666360 35 (P 0x7d70) (P 0x7270)),(P 0x65)]

theorem checkHp1_p15_17_72 : checkKAll (15) (104) 17 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 72)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_72 = true := by rfl

def hp1Cert_p15_17_77 : List CertTree :=
[(B 0x655f5e595756504f4a49484342 50 (P 0x63b0a97d61) (P 0x9b9a7d)),(B 0x6657524a464341 42 (P 0x68625e5d53514f49484742) D),(P 0x8e7f66605e),(P 0x666560),(P 0x6c685d5857),(P 0x6d66605e),(B 0x6e665f57524a464341 42 (P 0x675e53514f49484742) D),(B 0x664a4341 42 (P 0x4742) D),(B 0x6058575351 65 D (B 0xa367 29 D (B 0x55 35 (P 0x7f7861) (B 0x6661 42 (P 0x6c62) (P 0x766d62)))))]

theorem checkHp1_p15_17_77 : checkKAll (15) (109) 17 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 77)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_77 = true := by rfl

def hp1Cert_p15_17_80 : List CertTree :=
[(P 0x6362),(B 0x575047433e3a 42 (P 0x7e7771675f5d5c5b524442) D),(B 0x7d66624c3e 42 (P 0x6a5c5756514742) D),(P 0x665f545148),(B 0x7b77665f5b5552514846 42 (P 0x5c47) D),(B 0x66605f5047433e3c 42 (P 0x695c5b5a524442) D),(B 0x593e 42 (B 0x77685647 51 (P 0x655b4d4b484239) (P 0x5c5bbd655f575048)) D),(P 0x62),(B 0x57433e3130 24 (P 0x6e625f5e5c49484732) (B 0x4a 42 (P 0x715f5e5c494847) D))]

theorem checkHp1_p15_17_80 : checkKAll (15) (112) 17 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 80)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_80 = true := by rfl

def hp1Cert_p15_17_81 : List CertTree :=
[(B 0x65504f 29 (P 0x716c) (P 0x63)),(B 0x7266605a585752514e4c4b 42 (P 0x55) D),(B 0x7d6b66615e57545251 42 (P 0x5b) D),(P 0x6c665e),(P 0x665e),(P 0x6c67665e),(B 0x6e66615f5e57 42 (P 0x5b5a) D),(B 0x6b68665957514f 42 (P 0x5b5a) D),(B 0x66605a5754524c4b 42 (P 0x7b7876726c6963) D),(P 0x5f4a),(B 0x66575251504745 71 (P 0x9f68615a) (B 0x4c 72 (P 0x61605a) (B 0x4b 24 (P 0x6b65605f5a49) (B 0x625f 42 (P 0x6b5e5c5a) D))))]

theorem checkHp1_p15_17_81 : checkKAll (15) (113) 17 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 81)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 81)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_81 = true := by rfl

def hp1Cert_p15_17_92 : List CertTree :=
[(B 0x5956504f4a48413b3a39 42 (P 0x77716562535144) (B 0 81 (P 0x71655a5754535136) (B 0x574942 71 (P 0x746e686553514740) (B 0x6540 80 (P 0x63625f3e) (B 0x5f 29 (P 0x7b716c5d37) (B 0x5137 57 (P 0x6f6c534e) (B 0xae6f 35 (P 0x5e5b) (B 0 51 (P 0x7875) (B 0 59 (B 0x71 50 (B 0 66 (B 0 72 (P 0x5d) (K 0)) (P 0x63)) (P 0x73)) (B 0x74 65 (B 0x6e 44 (B 0 66 (P 0x66) (B 0 72 (K 0) (P 0x60))) (P 0x7c)) (P 0x716e))))))))))),(B 0x5756504f494843423b3a39 42 (B 0x7199776b5d5344 51 (P 0x4d) (P 0x69)) D),(B 0x57565251 42 (P 0x957753) D),(B 0x5f5e57565251 42 (P 0x53) D),(P 0x7b776c68625d575149484240),(B 0x59494842403a39 42 (B 0xa377683b 66 (P 0x545351443c) (P 0x6c69665d5351)) D),(B 0x5f575652504f494843423b3a39 42 (P 0x7771685d44) D),(P 0x5f5a)]

theorem checkHp1_p15_17_92 : checkKAll (15) (124) 17 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 92)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_92 = true := by rfl

def hp1Cert_p15_17_95 : List CertTree :=
[(B 0x5f5c535251 29 (P 0x655855) (B 0x55 72 (B 0x60 65 D (P 0x71)) (P 0x6360))),(B 0x5c585251504d4c 42 (P 0x776556) D),(B 0x5752504c4846413938 42 (P 0x3e) D),(B 0x57 42 D D),(B 0x5753504c4841 42 (P 0x563e) D),(B 0x5753504c48413938 42 (P 0x3e) D),(P 0x5c5a58),(B 0x5c52514f4d2b 39 (P 0x625f53) (B 0 42 (P 0x9c7762) (B 0 24 (B 0x655f5650 72 (B 0x60 44 (P 0x7e) (P 0x7b)) (P 0x6360)) D)))]

theorem checkHp1_p15_17_95 : checkKAll (15) (127) 17 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 95)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 95)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_95 = true := by rfl

def t_p15_17_102_0 : CertTree := (B 0x555251504f 72 D (B 0x60 92 (P 0x4c) (B 0x6553 35 (P 0x6354) (P 0x7154))))
theorem ct_p15_17_102_0 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_0 = true := by rfl
def t_p15_17_102_1 : CertTree := (B 0x5d52514e48 24 (P 0x655f5c58) (B 0x5549 57 (P 0x7e7b6f60) (B 0x6f 72 (P 0x66605854) (B 0x60 59 (P 0x645854) (B 0x6c 35 (P 0x5e544c) (B 0x54 66 (B 0x5e 65 (P 0x6a) (P 0x6b)) (P 0x665e)))))))
theorem ct_p15_17_102_1 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_1 = true := by rfl
def t_p15_17_102_2 : CertTree := (B 0x514843 81 (P 0xac7d5754524f4e45) (B 0x57 44 (P 0x5d5554524f4b) (B 0 57 (P 0xa192775d4e4c) (B 0x5d 51 (P 0x64b59e8f7a755e5c5452) (B 0x756352 59 (P 0x6c645a) (B 0 71 (P 0x615e59544f) (B 0 66 (P 0x6b6661) (P 0x7d7c7370665e54))))))))
theorem ct_p15_17_102_2 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_2 = true := by rfl
def t_p15_17_102_3 : CertTree := (B 0x5e574c48 57 (B 0x776f6e68 44 (P 0x4b) (P 0x5d)) (P 0x6f58))
theorem ct_p15_17_102_3 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_3 = true := by rfl
def t_p15_17_102_4 : CertTree := (B 0x5e57534c 50 (P 0x7251) (B 0x6b6251 51 (P 0x52) (P 0x63)))
theorem ct_p15_17_102_4 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_4 = true := by rfl
def t_p15_17_102_5 : CertTree := (P 0x57)
theorem ct_p15_17_102_5 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 44 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_5 = true := by rfl
def t_p15_17_102_6 : CertTree := (P 0x7255)
theorem ct_p15_17_102_6 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 50 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_6 = true := by rfl
def t_p15_17_102_7 : CertTree := (P 0x635c54)
theorem ct_p15_17_102_7 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 51 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_7 = true := by rfl
def t_p15_17_102_8 : CertTree := (P 0x6f)
theorem ct_p15_17_102_8 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 57 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_17_102_8 = true := by rfl
def t_p15_17_102_9 : CertTree := (P 0x57)
theorem ct_p15_17_102_9 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_9 = true := by rfl
def t_p15_17_102_10 : CertTree := (P 0x615e)
theorem ct_p15_17_102_10 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_10 = true := by rfl
def t_p15_17_102_11 : CertTree := (B 0x5957 42 (P 0x5d) (P 0x7c6b68))
theorem ct_p15_17_102_11 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_11 = true := by rfl
def t_p15_17_102_12 : CertTree := (B 0x5d5857 42 (P 0x6c) (P 0x6c))
theorem ct_p15_17_102_12 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_12 = true := by rfl
def t_p15_17_102_13 : CertTree := (B 0x5e57534c 59 (B 0x6d9f7b6c5a 51 (P 0x54) (P 0x52)) (P 0x95745a))
theorem ct_p15_17_102_13 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_13 = true := by rfl
def t_p15_17_102_14 : CertTree := (P 0x5c554c48)
theorem ct_p15_17_102_14 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_14 = true := by rfl
def t_p15_17_102_15 : CertTree := (B 0x5754 50 (P 0x72635251) (B 0x51 24 (P 0xb565615c5956535046) (B 0x4c 39 (P 0x7d) (B 0 80 (P 0x5c5546) (B 0x46 51 (P 0x6f615c52) (B 0x7552 59 (P 0xa674736d65) (B 0x5e5a 65 (P 0x5f) (P 0x7a))))))))
theorem ct_p15_17_102_15 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_15 = true := by rfl
def t_p15_17_102_16 : CertTree := (B 0x4844433f 51 (P 0x937a6b56b2b05c52) (B 0x52 44 (P 0x5d5655514f4b) (B 0 57 (P 0xa17b775d) (B 0 72 (P 0x7b5d4e) (B 0 50 (B 0x63574eb5605142 59 (P 0x5a56) (P 0x7b)) (P 0xa17b5d51))))))
theorem ct_p15_17_102_16 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_16 = true := by rfl
def t_p15_17_102_17 : CertTree := (B 0x5c535251504f 35 (P 0x9e7054) (B 0x5e54 57 (P 0x6f60) (P 0x71)))
theorem ct_p15_17_102_17 : checkOneKTree (15) (134) 17 102 0x40900321860a0c148921020000 0x40000000000000000000020000 0x20190c325860a4c908860000000 95 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_17_102_17 = true := by rfl
def hp1Cert_p15_17_102 : List CertTree := [t_p15_17_102_0,t_p15_17_102_1,t_p15_17_102_2,t_p15_17_102_3,t_p15_17_102_4,t_p15_17_102_5,t_p15_17_102_6,t_p15_17_102_7,t_p15_17_102_8,t_p15_17_102_9,t_p15_17_102_10,t_p15_17_102_11,t_p15_17_102_12,t_p15_17_102_13,t_p15_17_102_14,t_p15_17_102_15,t_p15_17_102_16,t_p15_17_102_17]

theorem checkHp1_p15_17_102 : checkKAll (15) (134) 17 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 102)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_17_102 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 17 102)) = 0x40900321860a0c148921020000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) = 0x40000000000000000000020000 := by rfl
  have hRem : (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (15))))) = 0x20190c325860a4c908860000000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_17_102
  refine checkKAll_of_dirs (cs1 := [t_p15_17_102_9,t_p15_17_102_10,t_p15_17_102_11,t_p15_17_102_12,t_p15_17_102_13,t_p15_17_102_14,t_p15_17_102_15,t_p15_17_102_16,t_p15_17_102_17]) (aBits := [24,29,32,35,39,42,44,50,51,57,59]) (bBits := [65,66,71,72,77,80,81,92,95]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_17_102_0 ?_; refine checkKDirList_cons_tree ct_p15_17_102_1 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_17_102_2 ?_; refine checkKDirList_cons_tree ct_p15_17_102_3 ?_; refine checkKDirList_cons_tree ct_p15_17_102_4 ?_; refine checkKDirList_cons_tree ct_p15_17_102_5 ?_; refine checkKDirList_cons_tree ct_p15_17_102_6 ?_; refine checkKDirList_cons_tree ct_p15_17_102_7 ?_; refine checkKDirList_cons_tree ct_p15_17_102_8 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_tree ct_p15_17_102_9 ?_; refine checkKDirList_cons_tree ct_p15_17_102_10 ?_; refine checkKDirList_cons_tree ct_p15_17_102_11 ?_; refine checkKDirList_cons_tree ct_p15_17_102_12 ?_; refine checkKDirList_cons_tree ct_p15_17_102_13 ?_; refine checkKDirList_cons_tree ct_p15_17_102_14 ?_; refine checkKDirList_cons_tree ct_p15_17_102_15 ?_; refine checkKDirList_cons_tree ct_p15_17_102_16 ?_; refine checkKDirList_cons_tree ct_p15_17_102_17 ?_; rfl

def hp0Cert_p15_17 : List (List CertTree) := [hp1Cert_p15_17_24,hp1Cert_p15_17_29,hp1Cert_p15_17_35,hp1Cert_p15_17_39,hp1Cert_p15_17_42,hp1Cert_p15_17_44,hp1Cert_p15_17_50,hp1Cert_p15_17_51,hp1Cert_p15_17_57,hp1Cert_p15_17_59,hp1Cert_p15_17_65,hp1Cert_p15_17_66,hp1Cert_p15_17_71,hp1Cert_p15_17_72,hp1Cert_p15_17_77,hp1Cert_p15_17_80,hp1Cert_p15_17_81,hp1Cert_p15_17_92,hp1Cert_p15_17_95,hp1Cert_p15_17_102]

theorem checkHp0_p15_17 : checkHp0Cert (15) 0x40900321860a0c14892102c804 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [24,29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_17 = true := by
  unfold hp0Cert_p15_17
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_29 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_17_102 ?_
  rfl

def hp1Cert_p15_24_29 : List CertTree :=
[]

theorem checkHp1_p15_24_29 : checkKAll (15) (68) 24 29 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 29)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_29 = true := by rfl

def hp1Cert_p15_24_32 : List CertTree :=
[(P 0x6f6e6c)]

theorem checkHp1_p15_24_32 : checkKAll (15) (71) 24 32 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 32)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_32 = true := by rfl

def hp1Cert_p15_24_35 : List CertTree :=
[(P 0x7877757473706b605f)]

theorem checkHp1_p15_24_35 : checkKAll (15) (74) 24 35 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 35)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_35 = true := by rfl

def hp1Cert_p15_24_42 : List CertTree :=
[(P 0x7a),(P 0x78)]

theorem checkHp1_p15_24_42 : checkKAll (15) (81) 24 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 42)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_42 = true := by rfl

def hp1Cert_p15_24_44 : List CertTree :=
[(P 0x695a59)]

theorem checkHp1_p15_24_44 : checkKAll (15) (83) 24 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 44)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_44 = true := by rfl

def hp1Cert_p15_24_50 : List CertTree :=
[(P 0x7d7a716f6c),(P 0x757372),(P 0x77737271),(P 0x7a71706c676564615d5c59585655535250)]

theorem checkHp1_p15_24_50 : checkKAll (15) (89) 24 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 50)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_50 = true := by rfl

def hp1Cert_p15_24_57 : List CertTree :=
[(P 0x7a72716f6e),(P 0x78736f6c6a)]

theorem checkHp1_p15_24_57 : checkKAll (15) (96) 24 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 57)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_57 = true := by rfl

def hp1Cert_p15_24_59 : List CertTree :=
[(P 0x7b6c635f5d59),(P 0x706e6a676661605f),(P 0x6b6a6967635f),(B 0x957f7e7d7a787471675e5c5953504f4c4a 32 (B 0 42 (K 0x736a) (P 0x6960)) (P 0x7b73)),(P 0x6361605f)]

theorem checkHp1_p15_24_59 : checkKAll (15) (98) 24 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 59)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_59 = true := by rfl

def hp1Cert_p15_24_65 : List CertTree :=
[(P 0x7d7a6f6c6b6a67655d),(P 0x6665),(P 0x6e6b60),(P 0x6d6c6b),(P 0x716e676665),(P 0x77766e6d6c6765),(B 0x7d7a74716e6d6b5e595856555352 51 (B 0x64 32 (B 0 35 D (B 0 57 (K 0) (P 0x51))) (P 0x57)) (P 0x6c64))]

theorem checkHp1_p15_24_65 : checkKAll (15) (104) 24 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 65)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_65 = true := by rfl

def hp1Cert_p15_24_66 : List CertTree :=
[]

theorem checkHp1_p15_24_66 : checkKAll (15) (105) 24 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_66 = true := by rfl

def hp1Cert_p15_24_71 : List CertTree :=
[(B 0x6c5f5d 42 (P 0x62) (P 0x7d726e68)),(P 0x6d605f),(P 0x78917d7b77716f6e6c6865625f5e585653504f),(P 0x6b6867),(B 0xa7987d7371685e585653504f 29 (P 0x6d676152) (P 0x6a6751)),(P 0x6b6867),(P 0x716e6d6c68615f),(P 0x58b2a3807e7d7a74716e6b68655f5c53504744),(B 0x7d7a746e6b6865565553504c4746444140 42 (P 0x958f7e7871706f) (B 0x7e 59 (P 0x5a4943) (B 0x714943 35 (P 0x54) (P 0x78)))),(P 0x5a)]

theorem checkHp1_p15_24_71 : checkKAll (15) (110) 24 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 71)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 71)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_71 = true := by rfl

def hp1Cert_p15_24_72 : List CertTree :=
[(B 0xa37b6c6763605f59 32 (P 0x57) (P 0x7d6f)),(P 0x6b67),(P 0x6967),(B 0x736e6765605d59 44 (P 0x7e6b63) (P 0x786b63)),(B 0x67605f5d5351 42 (P 0x62) (P 0x7e7d7b6e6d6c68))]

theorem checkHp1_p15_24_72 : checkKAll (15) (111) 24 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 72)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_72 = true := by rfl

def hp1Cert_p15_24_77 : List CertTree :=
[(B 0xb26c5f5d59544e4a 57 (B 0x7b6f6362 50 (P 0x7d716a6756) (P 0xa78a7d)) (P 0x7d93927b63)),(B 0xb26665605f5e595857565251504a 29 D (P 0x76726f67)),(P 0x8063ad787069615f5a5950),(B 0x7e7d7b74716f65625f5e5c5b595653504a 35 (P 0x54) (P 0x5a)),(P 0x6b6763625f),(P 0xa59e9c807f7d726e695f),(P 0x75726e695f),(P 0x6b6763625f),(P 0x7e7d7b74716e6d65625f5c5b5953504a),(B 0x6e625f5958 29 (P 0x76736760) (P 0x897a765b)),(P 0x5750),(B 0xbb7d6e625f56504c4a474140 59 (P 0x9b907b7774655e4f) (B 0x554f 42 (P 0x715a) (B 0x7e5b 32 (P 0x756f3f) (P 0x6766)))),(B 0x6c605f5d59544b4a 42 (P 0xa07b62) (P 0x7d6e62))]

theorem checkHp1_p15_24_77 : checkKAll (15) (116) 24 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 77)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_77 = true := by rfl

def hp1Cert_p15_24_80 : List CertTree :=
[(P 0x65),(P 0x6a),(P 0x807e7d74716f6e6b655f5c595856534f4a),(P 0x654847),(P 0x847f7874716e6d6b625f5e5c59534f4a474443),(B 0x807d7a7874716e6b6865625f5c56534744433e3a3735 44 (P 0xc26d40) (B 0x4f 42 (B 0x7e5d 59 (P 0x4e40) (P 0x6c40)) (P 0x6f463d))),(B 0x6e65625f5c59564f3d31 71 (P 0x686152) (B 0x6b5855 51 (P 0x7a66) (B 0x7a 29 (B 0 32 (B 0 35 (P 0x75) (B 0 42 D (B 0 50 D (B 0 57 D (B 0 59 D (B 0 66 (P 0x70) (B 0 72 (X 0 LeafCert.inExtraK0) (P 0x67)))))))) (P 0x6f)) (P 0x64))))]

theorem checkHp1_p15_24_80 : checkKAll (15) (119) 24 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 80)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_80 = true := by rfl

def hp1Cert_p15_24_81 : List CertTree :=
[(P 0x65),(P 0x6b6561)]

theorem checkHp1_p15_24_81 : checkKAll (15) (120) 24 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 81)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_81 = true := by rfl

def hp1Cert_p15_24_92 : List CertTree :=
[(B 0x5d595654504f4e4a4541403c3b 72 (P 0x7b6c46) (B 0x6c 57 (P 0x655a) (P 0x927b))),(B 0xa96f666059575651504a494841403f3b 71 (P 0x756847) (B 0x4f 42 (P 0x6244) (B 0x65 72 (P 0x4e) (P 0x7e72)))),(B 0x69595654504f4a424140 66 (P 0x6d6361574c) (P 0x80a2787570634c)),(B 0x9c7771625f595653504f4a4441 71 (P 0x5bc1b88d7e7d7b6f68) (B 0xb56f40 59 (P 0x766c58) (P 0x7458))),(P 0x5c5a59585651504f),(P 0x655f59554e),(P 0x655f59554e),(P 0x5c5a59585651504f),(B 0xaca37e7d74685f5653504f494741 59 (P 0x6d65) (B 0x9c6d 57 (P 0x58) (P 0x716b58))),(B 0xa26b62595653504f4a433e3b3a 71 (P 0x5855c19c7d7a747168) (B 0x40 51 (P 0x73716e645b5546) (B 0x7a 66 (P 0x6f6665645e57) (B 0x78 35 (P 0x42) (B 0x64 50 (P 0x45) (P 0x6355)))))),(P 0x6a69636148424140)]

theorem checkHp1_p15_24_92 : checkKAll (15) (131) 24 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 92)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 92)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_92 = true := by rfl

def hp1Cert_p15_24_95 : List CertTree :=
[(B 0x5f5d5c5956 72 (P 0x7e6c) (P 0x6f6c)),(P 0x605f5c59),(P 0x5f5c),(B 0x7165625f5c595653504d4c4a4440 50 (P 0x45) (P 0x7d746b58)),(P 0x67),(P 0x6a),(P 0x5756555352504a),(P 0x51504d),(P 0x605c59565453504d4a),(B 0x7a6b685f5c565350 42 D (P 0x7e65)),(B 0x65625f5c595653504d4a40 51 (P 0x575246) (B 0x6b46 44 (P 0x4b3f) (P 0x907e7d7c5e))),(B 0x5f5c5956504d4c4a46403d 29 (P 0x6f645d554e) (B 0 32 (P 0x64605855) (B 0 42 (P 0x5b584fb871656253) (B 0x656249 66 (P 0x7d7a6657) (B 0xb27a 35 (P 0x5e5b) (B 0 50 (P 0x7d6d) (B 0 59 (P 0x6d6c53) (B 0xae6d 57 (P 0x6b) (P 0x9d74)))))))))]

theorem checkHp1_p15_24_95 : checkKAll (15) (134) 24 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 95)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 95)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_95 = true := by rfl

def hp1Cert_p15_24_102 : List CertTree :=
[(P 0x65605d59564f),(P 0x7559585655),(P 0x6a),(P 0x6059585655),(B 0x5f595655 57 (P 0x7660) (P 0x71))]

theorem checkHp1_p15_24_102 : checkKAll (15) (141) 24 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 24 102)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (peelOutside (141) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_24_102 = true := by rfl

def hp0Cert_p15_24 : List (List CertTree) := [hp1Cert_p15_24_29,hp1Cert_p15_24_32,hp1Cert_p15_24_35,hp1Cert_p15_24_42,hp1Cert_p15_24_44,hp1Cert_p15_24_50,hp1Cert_p15_24_57,hp1Cert_p15_24_59,hp1Cert_p15_24_65,hp1Cert_p15_24_66,hp1Cert_p15_24_71,hp1Cert_p15_24_72,hp1Cert_p15_24_77,hp1Cert_p15_24_80,hp1Cert_p15_24_81,hp1Cert_p15_24_92,hp1Cert_p15_24_95,hp1Cert_p15_24_102]

theorem checkHp0_p15_24 : checkHp0Cert (15) 0x40900321860a0c14892102c804 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_24 = true := by
  unfold hp0Cert_p15_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_35 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_50 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_24_102 ?_
  rfl

def hp1Cert_p15_29_42 : List CertTree :=
[(P 0x947a7776757372716f6e6966),(B 0x6a9e948c8b8a7d7c7a78716f6b695b 32 (P 0x605d) (P 0x675d)),(P 0x94917a7776757372716f6e6c)]

theorem checkHp1_p15_29_42 : checkKAll (15) (86) 29 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 42)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_42 = true := by rfl

def hp1Cert_p15_29_50 : List CertTree :=
[(P 0x7f7c6d65a6a3a0988b7d7a736f6e665c55524f4e),(P 0x8f7f7e7d7a78776f6e65615e)]

theorem checkHp1_p15_29_50 : checkKAll (15) (94) 29 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 50)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_50 = true := by rfl

def hp1Cert_p15_29_51 : List CertTree :=
[(P 0x94938e8d8a807f7e7a786f5b58),(P 0x807d756f6c),(P 0x716f686661),(B 0x7d706e66645c 39 (P 0x5f5e) (P 0x6b5e))]

theorem checkHp1_p15_29_51 : checkKAll (15) (95) 29 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 51)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_51 = true := by rfl

def hp1Cert_p15_29_57 : List CertTree :=
[]

theorem checkHp1_p15_29_57 : checkKAll (15) (101) 29 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 57)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_57 = true := by rfl

def hp1Cert_p15_29_59 : List CertTree :=
[(B 0x7e7b776f664e 42 (P 0x56) D),(P 0x6d9e9d8e8b877f7d7b787761585554),(P 0x7271706e6d6c686362615e5d5c59585554),(P 0x69605e5d),(P 0x6a6764615e5d)]

theorem checkHp1_p15_29_59 : checkKAll (15) (103) 29 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 59)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 59)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_59 = true := by rfl

def hp1Cert_p15_29_65 : List CertTree :=
[(B 0x7e6f664d46 42 (B 0xaea6807f7a776b5d56524e4745 39 (P 0x65) (P 0x68)) D),(P 0x64635f555452),(P 0x605d5b58),(P 0x7f67a29e73716c6a5d5b585452)]

theorem checkHp1_p15_29_65 : checkKAll (15) (109) 29 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 65)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_65 = true := by rfl

def hp1Cert_p15_29_66 : List CertTree :=
[(B 0x7e6f49 42 (B 0x8077695d52514e 39 (P 0x5f5a59) (P 0x7f7d7c7a78756e6862)) D),(B 0x7e7d7875665148 42 (P 0x615d544f4e4c4b45) D),(P 0x59585751504f4e48),(P 0x54524f4e),(P 0x5351),(B 0x877e6e665f574d 42 (P 0x77726b695d5c5b5a5856514e) D)]

theorem checkHp1_p15_29_66 : checkKAll (15) (110) 29 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 66)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_66 = true := by rfl

def hp1Cert_p15_29_71 : List CertTree :=
[(B 0x7e66593f 42 (B 0x776f684e47 39 (P 0x5f5d41) (P 0x625d44)) D),(B 0x9a8e7f7a786c69645958504e4c474640 42 (P 0x44) D),(B 0x6c68645d59504e4746 35 (P 0x554c49) (P 0x6d654f49)),(B 0x7a786c6b645958504e4c474640 42 (P 0x44) D),(B 0x66594e484740 39 (P 0x41) (P 0x5c575046))]

theorem checkHp1_p15_29_71 : checkKAll (15) (115) 29 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 71)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_71 = true := by rfl

def hp1Cert_p15_29_72 : List CertTree :=
[(B 0x7b6f66 42 (B 0x77 39 (P 0x9a9493918d8b847e756c68625950) (P 0xabaa9080756c63625d)) D),(P 0xa6a3a197927d7b786c696155544c4b45),(P 0x6863605d595854504b),(P 0x5654534b),(P 0x72706e6a696763605e52),(P 0x7b726e6a696763605e52),(P 0x7b7a736c6763605f),(B 0x8f7d786c6763605e5b584845 39 (P 0x59) (P 0x7470)),(B 0x997e7b6c636059 32 (P 0x666557) (P 0x726b6558))]

theorem checkHp1_p15_29_72 : checkKAll (15) (116) 29 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 72)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 72)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_72 = true := by rfl

def hp1Cert_p15_29_77 : List CertTree :=
[(B 0 42 (B 0xc6774e4a3e 39 (B 0x6d6660c27d756c685d59454441 35 (P 0x40) (P 0x67)) (P 0x474441)) D),(B 0x7d4e4a403a 42 (P 0x54534f443e) D),(B 0x7d6e594a 42 (P 0xa1776c68625d4e44) D),(P 0x98807e726f6763625f5e5d54),(B 0x6e5f413c 42 (P 0x685c473e3b) D),(B 0x574a4841 42 (P 0x473e) D),(B 0x594e4a403a 42 (P 0x534f443e) D),(B 0x7b544b4a453f 42 (P 0x6b675c44) D)]

theorem checkHp1_p15_29_77 : checkKAll (15) (121) 29 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 77)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_77 = true := by rfl

def hp1Cert_p15_29_80 : List CertTree :=
[(B 0 42 (B 0x774e3e 39 (P 0x65413c38) (P 0x6867665f443c3b)) D),(B 0x3e 42 (P 0x6a65635f5554503b) D),(P 0x6c6463),(P 0x605d56544e49),(B 0x6b5d594e403e 42 (B 0xb57e6f6854524947453b 32 (P 0x46) (P 0x8b7f8f77735b)) D),(P 0x6b6a),(B 0 42 (B 0x774e4a3e 39 (P 0x65413c38) (P 0x685f443c3b)) D)]

theorem checkHp1_p15_29_80 : checkKAll (15) (124) 29 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 80)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_80 = true := by rfl

def hp1Cert_p15_29_81 : List CertTree :=
[(B 0xa9806f6c6966635d5a55524e4b 35 (P 0x7772615b) (P 0x4c)),(P 0x897d756f6963615d57),(P 0x7e7b75726c696763615e5a585755),(P 0x6b)]

theorem checkHp1_p15_29_81 : checkKAll (15) (125) 29 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 81)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 81)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_81 = true := by rfl

def hp1Cert_p15_29_92 : List CertTree :=
[(B 0x665d544e45403c32 42 (P 0x776b673e) D),(B 0x5d56544e4645 42 (B 0x9e775344 66 (P 0x64574f) (P 0x907d)) D),(B 0x99776f5d544e4645403d3c 72 (P 0x4b42) (P 0xa19897969080726362)),(P 0x675f5e5d)]

theorem checkHp1_p15_29_92 : checkKAll (15) (136) 29 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 92)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_92 = true := by rfl

def hp1Cert_p15_29_95 : List CertTree :=
[(B 0x5d5c 35 (P 0x7064615b) (P 0x67a6645e)),(B 0x5d5450 42 (P 0x625c56) D),(B 0x5d5c5554 42 D D),(B 0x675d5c 35 (P 0x645e5b) (P 0x615e5b))]

theorem checkHp1_p15_29_95 : checkKAll (15) (139) 29 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 95)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_95 = true := by rfl

def hp1Cert_p15_29_102 : List CertTree :=
[(P 0x6f6c66605d5a5857555452514e),(B 0x75605d5a4f4e3d3c3a 42 (P 0x719f9e77) (B 0 95 (P 0x7062615c5b) (B 0x55 57 (P 0x807b5b) (B 0 59 (P 0x7ca66c54) (B 0 72 (P 0x726c54) (B 0xa6a06c 39 (P 0x6e68) (B 0 92 (P 0x6e58) (P 0x705e)))))))),(P 0x605f5e5d5a5958555450),(P 0x5d),(B 0x7d69605d5a544e4c49 71 (P 0x9c7a9e785b59) (B 0x9e93785b 39 (P 0x50) (P 0x65))),(P 0x5d),(P 0x7b7170),(P 0xa59e807c727167605d5854),(P 0x56),(P 0x56),(P 0xa5a39e80727167605d5854),(P 0x5d),(B 0x7d69605d5a544e4c49 77 (P 0x4a) (B 0x6e 65 (P 0x5655) (B 0x6a6355 71 (B 0x7a5b 39 (B 0 51 D (B 0 57 (P 0x4d) (B 0 59 (P 0x71) (B 0 72 (P 0x4f) (B 0 80 (P 0x47) (X 0 LeafCert.inExtraK0)))))) (P 0x50)) (P 0x7a725b)))),(P 0x7d6e67605f5e5d58555450),(B 0x605d5c5a53504e 42 (P 0x615b) (B 0x625b 57 (P 0x7b) (P 0x71)))]

theorem checkHp1_p15_29_102 : checkKAll (15) (146) 29 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 29 102)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 102)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_29_102 = true := by rfl

def hp0Cert_p15_29 : List (List CertTree) := [hp1Cert_p15_29_42,hp1Cert_p15_29_50,hp1Cert_p15_29_51,hp1Cert_p15_29_57,hp1Cert_p15_29_59,hp1Cert_p15_29_65,hp1Cert_p15_29_66,hp1Cert_p15_29_71,hp1Cert_p15_29_72,hp1Cert_p15_29_77,hp1Cert_p15_29_80,hp1Cert_p15_29_81,hp1Cert_p15_29_92,hp1Cert_p15_29_95,hp1Cert_p15_29_102]

theorem checkHp0_p15_29 : checkHp0Cert (15) 0x40900321860a0c14892102c804 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_29 = true := by
  unfold hp0Cert_p15_29
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_42 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_29_102 ?_
  rfl

def hp1Cert_p15_32_42 : List CertTree :=
[(P 0x6261605e5d5b5a5857),(P 0x5f5e5d5b5a5857)]

theorem checkHp1_p15_32_42 : checkKAll (15) (89) 32 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 42)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 42)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_42 = true := by rfl

def hp1Cert_p15_32_44 : List CertTree :=
[(P 0x8c8b807f7e7772716c6b696662)]

theorem checkHp1_p15_32_44 : checkKAll (15) (91) 32 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 44)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 44)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_44 = true := by rfl

def hp1Cert_p15_32_50 : List CertTree :=
[(P 0x62615352),(B 0xa9a3989794918f8b857d7b7a7774736e665b55 42 (P 0x54) D)]

theorem checkHp1_p15_32_50 : checkKAll (15) (97) 32 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 50)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 50)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_50 = true := by rfl

def hp1Cert_p15_32_51 : List CertTree :=
[(B 0x97969391908e8d8b8a807f7d7c7a75554c 42 (B 0xb09d67655a 39 (P 0x57) (P 0x5d)) D),(P 0x6c656463625d),(P 0x7c7b77766d6b696564615c5a5752),(P 0x8b807a787372706f6d676463625d),(B 0x9385807f7d71574c4b 39 (P 0x6864635f5c595450) (P 0xa59d9c96947776746f))]

theorem checkHp1_p15_32_51 : checkKAll (15) (98) 32 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 51)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 51)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_51 = true := by rfl

def hp1Cert_p15_32_57 : List CertTree :=
[]

theorem checkHp1_p15_32_57 : checkKAll (15) (104) 32 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 57)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 57)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_57 = true := by rfl

def hp1Cert_p15_32_59 : List CertTree :=
[(B 0x7d7c78777566524f 42 (P 0x62615e5a5756) D),(P 0xa1a09593867d7c777675706f68665857),(P 0x6c6b6a67665a585756),(B 0xa6948b80777473716f6e6660585755 42 (P 0x6b62) D),(B 0x938b807774706f6760585754 42 (P 0x625a53) D)]

theorem checkHp1_p15_32_59 : checkKAll (15) (106) 32 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 59)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 59)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_59 = true := by rfl

def hp1Cert_p15_32_65 : List CertTree :=
[(B 0x7d7875663f 42 (B 0x6052514dbd7769615a5647 39 (P 0x50) (P 0x53)) D),(B 0xb8a1947f77716f665f55524f4d4c4846 39 (P 0x44) (P 0x5857))]

theorem checkHp1_p15_32_65 : checkKAll (15) (112) 32 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 65)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_65 = true := by rfl

def hp1Cert_p15_32_66 : List CertTree :=
[(B 0x917a726da37d787563616055 42 (P 0x69) D),(P 0x5f5e),(P 0x807b787775726b69605e5c5655),(P 0x877e75706f67605e),(B 0x6e5f4d 42 (B 0xaf988f77605a5651 35 D (P 0x534c)) D)]

theorem checkHp1_p15_32_66 : checkKAll (15) (113) 32 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 66)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 66)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_66 = true := by rfl

def hp1Cert_p15_32_71 : List CertTree :=
[(B 0x7566593f 42 (P 0x7e7c777671696865615a4b473e) D),(P 0x75746b6766),(P 0x7b775a5957564c48),(B 0x7a6659433f3d 42 (P 0x6e6b684d4c48473e) D),(B 0x7a78756f605955 42 (P 0x56) D)]

theorem checkHp1_p15_32_71 : checkKAll (15) (118) 32 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 71)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 71)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_71 = true := by rfl

def hp1Cert_p15_32_72 : List CertTree :=
[(B 0x7566 42 (B 0xbd7b7747 66 (P 0x7a6d6a615d4539) (B 0x58ab6c69b9b37d5d51423c 39 (P 0x63a06b68655550) (P 0x68))) D),(P 0xa194938d867e7c78756f6c66635957504f4e48413c),(P 0x997b787766635d57564f4e4742),(B 0xa38e7a756f6657423c 42 (P 0x4d4948443d) D),(P 0x7a756f6d6c676361),(B 0x6659 42 (P 0x3e) D)]

theorem checkHp1_p15_32_72 : checkKAll (15) (119) 32 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 72)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 72)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_72 = true := by rfl

def hp1Cert_p15_32_77 : List CertTree :=
[(B 0x7d3a 42 (B 0x774a3e 39 (P 0xa19a6e66bf76756f696859484441) (P 0x4441)) D),(B 0x7d6f6e6665594a 42 (P 0x6261604744) D),(P 0x7b716c6867666261605857),(B 0x66594641403f3a 42 (P 0x76756867626053513b) D),(B 0x756f574f4e4a4842 42 (P 0x44) D)]

theorem checkHp1_p15_32_77 : checkKAll (15) (124) 32 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 77)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_77 = true := by rfl

def hp1Cert_p15_32_80 : List CertTree :=
[(B 0x753a 42 (B 0x77693e 39 (P 0x403f3b) (P 0xa7a19b706f574844)) D),(P 0x6f66),(B 0x7b7768666057504844433f 66 (P 0x42) (P 0x5a564c)),(B 0x6f6659433f 42 (B 0x7b77686057443e 51 (P 0x5a55514c47) (P 0x5a555147)) D),(B 0x4a 42 (B 0x776b3e 39 (P 0x413f3b) (P 0x4441)) D)]

theorem checkHp1_p15_32_80 : checkKAll (15) (127) 32 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 80)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_80 = true := by rfl

def hp1Cert_p15_32_81 : List CertTree :=
[(B 0x7d6f63454239 42 (B 0x77 71 (B 0x61c46866594740 59 D (B 0x6d69534c 51 (P 0x50) (B 0x7851 65 (P 0x43) (P 0x6b5e54)))) (P 0x72696866614440)) D),(P 0x41),(B 0x77756f68664f4c4742 59 (P 0x4e4b493f) (P 0x76716c605a5349)),(B 0x7e7b756142 42 (P 0x7471706c686766625d5a5958534c4b) D),(P 0xa59e8f7e7d756f66605452),(B 0x9e6f6e6967605f5452514f 42 (P 0x6d625e5a50) D),(P 0x4e),(B 0x787572696663615a54524c4b 42 (P 0x77) D),(B 0x4339 42 (B 0x77563e 39 (P 0x3b) (B 0x6f44 35 (P 0x9e7d727069665552454236) (B 0x7569544c36 77 (P 0x37) (B 0x686661605f 72 (P 0x3c) (B 0x7e 50 (P 0x5245) (B 0x6345 59 D (P 0x655c4f))))))) D)]

theorem checkHp1_p15_32_81 : checkKAll (15) (128) 32 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 81)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 81)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_81 = true := by rfl

def hp1Cert_p15_32_92 : List CertTree :=
[(B 0x666160 42 (P 0x9677) D),(B 0x6661605f5857565251 42 (P 0x53) D),(B 0xa09f9c95776660575352514948 72 (P 0x5d) (P 0x7b67))]

theorem checkHp1_p15_32_92 : checkKAll (15) (139) 32 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 92)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_92 = true := by rfl

def hp1Cert_p15_32_95 : List CertTree :=
[(B 0x66575048413f3d38 42 (P 0x61603e) D),(B 0x605c5755 42 D D),(B 0x64603a38 42 (P 0x6b) D)]

theorem checkHp1_p15_32_95 : checkKAll (15) (142) 32 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 95)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_95 = true := by rfl

def hp1Cert_p15_32_102 : List CertTree :=
[(P 0x6f66635d5b5a58575452514f4e403f37),(B 0x59574e4c48 81 (P 0x696154) (P 0x7554)),(B 0x57534e4c 39 D (B 0xa6655c 50 (P 0x6051) (B 0x51 71 (B 0x6866 59 D (P 0x74)) (P 0x7b716866)))),(P 0xb88d7e7b75726f6c696663605d5a57545148453f),(B 0x696057514e 72 (P 0x635d5b5a58) (B 0x5d 51 (P 0x524d) (B 0x72 42 (P 0x7d625b) (B 0x5b 71 (P 0x74665e59) (B 0x66 80 (P 0x5550) (B 0x80 81 (P 0x544f) (B 0x6f 39 (P 0x71685f) (B 0 66 (B 0x61 57 (P 0x7a71) (B 0x7a 59 (P 0x7c) (P 0x5a))) (B 0x6361 59 (P 0x5a) (P 0x73)))))))))),(B 0x6357 81 (B 0x7d7554 39 (P 0x59) (P 0x65615b)) (P 0x695b54)),(P 0x6c625d5b),(B 0x776f695a575451 42 (P 0x9b7c7b76) (P 0x7c74a67b65)),(P 0xa19380716966645d5a57),(B 0x90745d5a 42 (P 0x6d68) (P 0x807e7b)),(P 0x6c625b),(P 0x6f625b57),(B 0x7d75696354514e 65 (P 0x5249) (P 0x605d5b5a52)),(B 0x57534e4c 39 D (B 0x5f 81 (P 0x7e75696154) (B 0x9c6954 71 (P 0x665e) (P 0x7b5e)))),(P 0x4d4c48)]

theorem checkHp1_p15_32_102 : checkKAll (15) (149) 32 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 32 102)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_32_102 = true := by rfl

def hp0Cert_p15_32 : List (List CertTree) := [hp1Cert_p15_32_42,hp1Cert_p15_32_44,hp1Cert_p15_32_50,hp1Cert_p15_32_51,hp1Cert_p15_32_57,hp1Cert_p15_32_59,hp1Cert_p15_32_65,hp1Cert_p15_32_66,hp1Cert_p15_32_71,hp1Cert_p15_32_72,hp1Cert_p15_32_77,hp1Cert_p15_32_80,hp1Cert_p15_32_81,hp1Cert_p15_32_92,hp1Cert_p15_32_95,hp1Cert_p15_32_102]

theorem checkHp0_p15_32 : checkHp0Cert (15) 0x40900321860a0c14892102c804 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_32 = true := by
  unfold hp0Cert_p15_32
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_32_102 ?_
  rfl

def hp1Cert_p15_35_42 : List CertTree :=
[(P 0x72706f6d6261605e)]

theorem checkHp1_p15_35_42 : checkKAll (15) (92) 35 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 42)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_42 = true := by rfl

def hp1Cert_p15_35_44 : List CertTree :=
[]

theorem checkHp1_p15_35_44 : checkKAll (15) (94) 35 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 44)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 44)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_44 = true := by rfl

def hp1Cert_p15_35_51 : List CertTree :=
[(P 0x5351),(P 0x7c6c6b5d)]

theorem checkHp1_p15_35_51 : checkKAll (15) (101) 35 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 51)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 51)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_51 = true := by rfl

def hp1Cert_p15_35_57 : List CertTree :=
[]

theorem checkHp1_p15_35_57 : checkKAll (15) (107) 35 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 57)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_57 = true := by rfl

def hp1Cert_p15_35_59 : List CertTree :=
[(P 0x867f7e78766d6968675e5c5a585554),(P 0x78746f6a695d5a585655)]

theorem checkHp1_p15_35_59 : checkKAll (15) (109) 35 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 59)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 59)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_59 = true := by rfl

def hp1Cert_p15_35_65 : List CertTree :=
[(P 0x78706e),(B 0x7c76759a807d787771584f4c4946 42 (P 0x44) D)]

theorem checkHp1_p15_35_65 : checkKAll (15) (115) 35 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 65)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_65 = true := by rfl

def hp1Cert_p15_35_66 : List CertTree :=
[(P 0x7871706d62615e5c),(P 0x7f7872706e666463615f5756)]

theorem checkHp1_p15_35_66 : checkKAll (15) (116) 35 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 66)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 66)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_66 = true := by rfl

def hp1Cert_p15_35_71 : List CertTree :=
[(B 0 42 (B 0x9c7e706f696862615a53 51 D (P 0x7671635f)) D),(B 0xa47b78777069686563615e5a5956524f4b 51 (P 0x7a71) (P 0x7571)),(B 0x7a5942 42 (P 0x53443e) D),(P 0x7a78706e686663615e5c595751504f4c484745)]

theorem checkHp1_p15_35_71 : checkKAll (15) (121) 35 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 71)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_71 = true := by rfl

def hp1Cert_p15_35_72 : List CertTree :=
[(B 0x6c5d59504e 59 (P 0x635e5c5a53514b) (B 0x786e68a09f76635f5a53 42 (P 0x706d) D)),(P 0x444240),(P 0x9d969491807d7873726a615e5a5855514f4e4c4240),(P 0x96807a7574706c6a61605f5e5d5a585755514f4e4c),(B 0x8f77736964635e5d5c5a585551 42 D D),(B 0x61bf937e7d7a75665d57514f4c484540 42 (P 0x9a977772706c645c4644) D),(B 0x59 42 (P 0x8b7e7b776f68615d5a4e3e) D)]

theorem checkHp1_p15_35_72 : checkKAll (15) (122) 35 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 72)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_72 = true := by rfl

def hp1Cert_p15_35_77 : List CertTree :=
[(B 0x7d6e5f59504a 42 (P 0x6244) D),(B 0x9771706f6962615b5a54 44 (P 0x7364) (P 0x7e64)),(B 0x7d65594a41 42 (P 0x76706963623e) D),(B 0x7d6c5d4e4a 42 (P 0x44) D)]

theorem checkHp1_p15_35_77 : checkKAll (15) (127) 35 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 77)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_77 = true := by rfl

def hp1Cert_p15_35_80 : List CertTree :=
[(B 0x77706f695a4b4342 66 (P 0x7463615f45) (P 0x789e968d7d685f5655)),(B 0x7d3a 42 (B 0x77694a3e 39 (P 0x593b38) (P 0x5b413d3b)) D)]

theorem checkHp1_p15_35_80 : checkKAll (15) (130) 35 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 80)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_80 = true := by rfl

def hp1Cert_p15_35_81 : List CertTree :=
[(B 0x93897e7d7c76756f636159575448 42 (P 0x49) D),(B 0x7d77756f6357484542 71 (P 0xa77b7469686661594740) (B 0x7b786961494440 44 (B 0x8d7f7671655d554c 72 D (P 0x3f)) (P 0x5d55))),(P 0x4a48),(B 0x7d756f69574845434239 42 (B 0x55c49e77563e 71 (P 0x5a) (B 0xa2907868 59 (P 0x5b4c40) (P 0xa47f7b))) D)]

theorem checkHp1_p15_35_81 : checkKAll (15) (131) 35 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 81)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_81 = true := by rfl

def hp1Cert_p15_35_92 : List CertTree :=
[(B 0x5f59413d 42 (P 0x533e) D),(B 0x775a534c4b 81 (P 0x575448) (B 0x9f9e6f6954 51 (B 0x6b655c 72 (P 0x60) (B 0x7a71 44 (B 0 65 (B 0 71 D (K 0)) (P 0x67)) (P 0x55))) (P 0x75655e5c)))]

theorem checkHp1_p15_35_92 : checkKAll (15) (142) 35 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 92)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_92 = true := by rfl

def hp1Cert_p15_35_95 : List CertTree :=
[(B 0x3a 42 (P 0x3e3b) D),(P 0x7771686261),(B 0x413a 42 (B 0xc6774d3e 44 (P 0x9a979594765d5c5a49) (P 0x656463613d)) D)]

theorem checkHp1_p15_35_95 : checkKAll (15) (145) 35 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 95)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_95 = true := by rfl

def hp1Cert_p15_35_102 : List CertTree :=
[(B 0x594f4e 51 (P 0x605f) (B 0 77 (P 0x746e635f5e5554504c) (B 0 59 (P 0x6d6c68635f55544b) (B 0x5a 92 (B 0xa36e5f565450 42 (P 0x53) (P 0x786968)) (P 0x7868a46e5f5e555453504c))))),(B 0x4f4e 66 (P 0x756b635c5452) (B 0 71 (P 0x9e6866) (B 0x6861 92 (P 0x7b69ada69e7d624c) (B 0x655c554c 51 (B 0x977a6b52 44 (P 0x5d5a54) (P 0x4b)) (P 0x756b635452))))),(B 0x5d5a4f 77 (P 0x8d7d7c766e6d6c655e4c) (B 0x9e6c 42 (P 0x737271686255) (B 0 51 (P 0x61605c5b52) (B 0x5b 57 (P 0xada3968f807762) (B 0 80 (P 0x61605855) (B 0 66 (P 0x8e8d898055) (B 0 92 (P 0x7b745f56) (B 0x5e4c 71 (P 0x786b6655) (B 0 81 (B 0x6160 65 D (P 0x7a)) (P 0x60adac977b61)))))))))),(P 0x6a),(P 0x9d7c7b77635e),(P 0x635d),(B 0x635f5e5d5655544e 42 (P 0x60) (P 0xa17b65)),(B 0x6261605c504f4e 44 (B 0x5d 51 (B 0 57 (P 0x70) (P 0x6a)) (P 0x6b)) (P 0x635d))]

theorem checkHp1_p15_35_102 : checkKAll (15) (152) 35 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 35 102)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_35_102 = true := by rfl

def hp0Cert_p15_35 : List (List CertTree) := [hp1Cert_p15_35_42,hp1Cert_p15_35_44,hp1Cert_p15_35_51,hp1Cert_p15_35_57,hp1Cert_p15_35_59,hp1Cert_p15_35_65,hp1Cert_p15_35_66,hp1Cert_p15_35_71,hp1Cert_p15_35_72,hp1Cert_p15_35_77,hp1Cert_p15_35_80,hp1Cert_p15_35_81,hp1Cert_p15_35_92,hp1Cert_p15_35_95,hp1Cert_p15_35_102]

theorem checkHp0_p15_35 : checkHp0Cert (15) 0x40900321860a0c14892102c804 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_35 = true := by
  unfold hp0Cert_p15_35
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_44 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_35_102 ?_
  rfl

def hp1Cert_p15_39_42 : List CertTree :=
[]

theorem checkHp1_p15_39_42 : checkKAll (15) (96) 39 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 42)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_42 = true := by rfl

def hp1Cert_p15_39_44 : List CertTree :=
[]

theorem checkHp1_p15_39_44 : checkKAll (15) (98) 39 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 44)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 44)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_44 = true := by rfl

def hp1Cert_p15_39_50 : List CertTree :=
[(P 0x7b7a78767574736f)]

theorem checkHp1_p15_39_50 : checkKAll (15) (104) 39 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 50)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 50)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_50 = true := by rfl

def hp1Cert_p15_39_57 : List CertTree :=
[]

theorem checkHp1_p15_39_57 : checkKAll (15) (111) 39 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 57)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_57 = true := by rfl

def hp1Cert_p15_39_59 : List CertTree :=
[(P 0x7d716f6e6d6c68625f5e5c)]

theorem checkHp1_p15_39_59 : checkKAll (15) (113) 39 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 59)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 59)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_59 = true := by rfl

def hp1Cert_p15_39_65 : List CertTree :=
[(B 0x89807e7d7a746f6b68656259565553504d4441 51 (P 0x5748) (P 0x60525146))]

theorem checkHp1_p15_39_65 : checkKAll (15) (119) 39 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 65)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 65)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_65 = true := by rfl

def hp1Cert_p15_39_71 : List CertTree :=
[(B 0x77746f686253 65 (P 0x8e897e7d7b7a655e5b) (P 0x7b6e67656456))]

theorem checkHp1_p15_39_71 : checkKAll (15) (125) 39 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 71)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 71)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_71 = true := by rfl

def hp1Cert_p15_39_72 : List CertTree :=
[(P 0x6f6c605d51)]

theorem checkHp1_p15_39_72 : checkKAll (15) (126) 39 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 72)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (peelOutside (126) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_72 = true := by rfl

def hp1Cert_p15_39_77 : List CertTree :=
[(B 0x7d776e68594a4441 59 (P 0xa6a4a38f8380749f907c7b76756d53) (B 0x53 51 (P 0x95807b74655f5750) (B 0x757471 71 (B 0x7b40 65 (P 0x4f4d) (P 0xa07e7c6f6c665b585552)) (B 0x95807e7b6f65625f4c47 44 (P 0x5e5d) (P 0x5d)))))]

theorem checkHp1_p15_39_77 : checkKAll (15) (131) 39 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 77)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 77)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_77 = true := by rfl

def hp1Cert_p15_39_80 : List CertTree :=
[(P 0x8f897e7d7a74716e6b6865625c595855534c),(P 0x6c68),(P 0x7573706e57555347),(P 0x76),(B 0x7c6b625c534744 42 (P 0x6fb58f897e7d7b7a74716e) D),(P 0x72)]

theorem checkHp1_p15_39_80 : checkKAll (15) (134) 39 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 80)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 80)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_80 = true := by rfl

def hp1Cert_p15_39_81 : List CertTree :=
[]

theorem checkHp1_p15_39_81 : checkKAll (15) (135) 39 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 81)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (peelOutside (135) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_81 = true := by rfl

def hp1Cert_p15_39_92 : List CertTree :=
[(B 0x7768625f5953504c41403e 66 (P 0x57) (B 0x7d61 51 (P 0x8f807e7b746e6b65) (B 0x6e 80 (P 0x6c6b65584946) (B 0x9c6b4946 71 (P 0x744f) (B 0x6f52 44 (P 0x64) (P 0x67))))))]

theorem checkHp1_p15_39_92 : checkKAll (15) (146) 39 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 92)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 92)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_92 = true := by rfl

def hp1Cert_p15_39_95 : List CertTree :=
[(B 0x776b6865625f5c59534d49443e 77 (P 0x7b7a716e4f4c) (B 0x4f4c 81 (P 0x5448) (B 0xa9a66f 71 (P 0x5e) (P 0x7b5e)))),(B 0x5d4d3f 42 (P 0x6740) D),(P 0x69),(B 0x5f5553 42 (P 0x7b7574716e6b686562594f4c) D),(B 0xa68b7b776c685a4e4d 42 (P 0x7d7a6d625f5e) D),(P 0x767372706e646362615f5957),(P 0x66625f),(B 0x80766c6764615e5d5b5951 42 (P 0x5f5c) D),(B 0x9d7d756f6961575554534d48 42 (P 0x49) D)]

theorem checkHp1_p15_39_95 : checkKAll (15) (149) 39 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 95)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 95)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_95 = true := by rfl

def hp1Cert_p15_39_102 : List CertTree :=
[(B 0x6863625e5d59 66 (P 0x61) (P 0x73)),(P 0x6863625e),(P 0x62),(P 0x63),(B 0x63625d 72 D (P 0x67)),(B 0x685f5e5d595554 57 (P 0x7b6258) (P 0x7c6258))]

theorem checkHp1_p15_39_102 : checkKAll (15) (156) 39 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 39 102)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (peelOutside (156) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_39_102 = true := by rfl

def hp0Cert_p15_39 : List (List CertTree) := [hp1Cert_p15_39_42,hp1Cert_p15_39_44,hp1Cert_p15_39_50,hp1Cert_p15_39_57,hp1Cert_p15_39_59,hp1Cert_p15_39_65,hp1Cert_p15_39_71,hp1Cert_p15_39_72,hp1Cert_p15_39_77,hp1Cert_p15_39_80,hp1Cert_p15_39_81,hp1Cert_p15_39_92,hp1Cert_p15_39_95,hp1Cert_p15_39_102]

theorem checkHp0_p15_39 : checkHp0Cert (15) 0x40900321860a0c14892102c804 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_39 = true := by
  unfold hp0Cert_p15_39
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_50 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_65 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_39_102 ?_
  rfl

def hp1Cert_p15_42_44 : List CertTree :=
[]

theorem checkHp1_p15_42_44 : checkKAll (15) (101) 42 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 44)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_44 = true := by rfl

def hp1Cert_p15_42_50 : List CertTree :=
[(P 0x6f6e6c6b6a68)]

theorem checkHp1_p15_42_50 : checkKAll (15) (107) 42 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 50)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_50 = true := by rfl

def hp1Cert_p15_42_51 : List CertTree :=
[(P 0x95947d7b77767573726e696866636160)]

theorem checkHp1_p15_42_51 : checkKAll (15) (108) 42 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 51)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (peelOutside (108) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_51 = true := by rfl

def hp1Cert_p15_42_59 : List CertTree :=
[(P 0x6e6c6b6a69646362615e),(P 0x6e6c6b6a69646362615e)]

theorem checkHp1_p15_42_59 : checkKAll (15) (116) 42 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 59)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 59)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_59 = true := by rfl

def hp1Cert_p15_42_65 : List CertTree :=
[(P 0x6f6e6c6a686765615d5c5b),(P 0x776d6b6a6968676561605f5c575655534b4947),(P 0x7e7c7b7a767471706c6b67615e5c4e4d4c4744)]

theorem checkHp1_p15_42_65 : checkKAll (15) (122) 42 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 65)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_65 = true := by rfl

def hp1Cert_p15_42_66 : List CertTree :=
[(P 0x77),(P 0x78),(P 0x7e726e)]

theorem checkHp1_p15_42_66 : checkKAll (15) (123) 42 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (123) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_66 = true := by rfl

def hp1Cert_p15_42_71 : List CertTree :=
[(P 0x6c4b),(P 0x9594918d7f7d7a78776a696862615e5a59565552),(P 0x949186807c7877757371686665626159565552),(P 0x736362615856554e4c),(P 0x5453504d4c4744),(B 0x78775150 50 (P 0x706d) (P 0x7a6d))]

theorem checkHp1_p15_42_71 : checkKAll (15) (128) 42 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 71)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_71 = true := by rfl

def hp1Cert_p15_42_77 : List CertTree :=
[(P 0x72706e6a68676362615f),(B 0x7e7775716b6862615e5c5857534c4a47 59 (B 0x645a 65 D (X 0 LeafCert.inExtraK0)) (P 0x73655b)),(P 0x73726e6b6a686762615453524c4a),(P 0x716968676662),(B 0x776f68625f5e595853 50 (P 0x706e6a6351) (P 0x8f78908d7e7d7670)),(P 0x6c5d)]

theorem checkHp1_p15_42_77 : checkKAll (15) (134) 42 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 77)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_77 = true := by rfl

def hp1Cert_p15_42_80 : List CertTree :=
[(B 0x6c5d5c564b 71 (P 0x746b68615952) (P 0x6f686152)),(B 0x77706b525149 59 (P 0x53) (P 0x6c6158)),(P 0xa69d807f787775736b6a6866615f565552504c49),(B 0x907c7b6c6b5f5b5a 50 (P 0x605c) (P 0x7e726d)),(P 0x7f7c78776b6968665f5b5a5756555250),(B 0x61aca37c776f6b6859525049 66 (P 0x4c) (P 0xa68078736a5f)),(P 0x6c6b684e49),(P 0x62614f)]

theorem checkHp1_p15_42_80 : checkKAll (15) (137) 42 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 80)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_80 = true := by rfl

def hp1Cert_p15_42_81 : List CertTree :=
[(B 0x9493877f7e777675726b6a68625e5756544b4948 51 (P 0x5c) (P 0x5c)),(P 0x7f75716b696563625f5b574f4b4948),(P 0x6f),(B 0x756d6968625a57564f4b4948 51 (P 0x50) (P 0x937a7472655b)),(P 0x7675726f6c6963625d5b574f4b4948),(B 0x77756f695756544c484442 77 (P 0x625f41) (B 0x966db8937e76685f 44 (P 0x3f) (B 0x807f6a 50 (P 0x6545) (B 0x45 72 (P 0x5c) (P 0x635c)))))]

theorem checkHp1_p15_42_81 : checkKAll (15) (138) 42 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 81)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (peelOutside (138) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_81 = true := by rfl

def hp1Cert_p15_42_92 : List CertTree :=
[(B 0x6c5d544b403f3e 81 (P 0x4846) (P 0x6f624c46)),(B 0x9e7769535251 51 (P 0x4d) (P 0x6e)),(B 0x7d776b534d 81 (P 0x69625e4846) (B 0x75624946 59 (P 0x64615e4c) (B 0xa3a06d5c 65 (B 0x736e 71 D (B 0x68 72 (P 0x67) (K 0))) (P 0x9c6e6a)))),(B 0x7d7b766c5a4e 66 (P 0x6d665e5c55) (P 0x7e7c7472625f5e5c5553)),(P 0x706a67656461605f5654),(P 0x716b67656462615e5755),(P 0xa97f7a706f6e6d686766625f5e5b5a59),(P 0x716c67656463625d51),(B 0x80776e6b685f53504f4c 66 (P 0x977f63af7d787457) (P 0x73a39e92785c)),(P 0x6965625a5453)]

theorem checkHp1_p15_42_92 : checkKAll (15) (149) 42 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 92)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_92 = true := by rfl

def hp1Cert_p15_42_95 : List CertTree :=
[(P 0x68),(P 0x6a6867),(B 0x77716865625c5652504c4947 59 (P 0x5a4e) (B 0x9d7b6b6a 71 (P 0x61) (P 0x7a61))),(P 0x666564625a56),(P 0x666564625a56),(P 0x6c6b64625c),(P 0x6867654f4d)]

theorem checkHp1_p15_42_95 : checkKAll (15) (152) 42 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 95)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_95 = true := by rfl

def hp1Cert_p15_42_102 : List CertTree :=
[(P 0x686160),(B 0x6b615d5c5654 92 (P 0x7d6253) (P 0xa66a656453)),(P 0x6b6564635c5b),(P 0x6564),(P 0x63),(B 0x65625d5c5b5554 59 (P 0x726c645a) (P 0x7b74645a)),(P 0x71)]

theorem checkHp1_p15_42_102 : checkKAll (15) (159) 42 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (159) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_42_102 = true := by rfl

def hp0Cert_p15_42 : List (List CertTree) := [hp1Cert_p15_42_44,hp1Cert_p15_42_50,hp1Cert_p15_42_51,hp1Cert_p15_42_59,hp1Cert_p15_42_65,hp1Cert_p15_42_66,hp1Cert_p15_42_71,hp1Cert_p15_42_77,hp1Cert_p15_42_80,hp1Cert_p15_42_81,hp1Cert_p15_42_92,hp1Cert_p15_42_95,hp1Cert_p15_42_102]

theorem checkHp0_p15_42 : checkHp0Cert (15) 0x40900321860a0c14892102c804 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_42 = true := by
  unfold hp0Cert_p15_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_51 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_71 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_42_102 ?_
  rfl

def hp0Cert_p15_44 : List (List CertTree) :=
[[(B 0x9e6c69605e5d5a5855544f 72 (P 0x64) (P 0x917b)),(P 0x6c6463605d),(P 0x7770),(P 0x6c6963605e5d),(P 0x6c6963605e5d),(P 0x7d6d6763605f),(P 0x62605d)]]

theorem checkHp0_p15_44 : checkHp0Cert (15) 0x40900321860a0c14892102c804 44 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_44 = true := by rfl

def hp0Cert_p15_50 : List (List CertTree) :=
[[(B 0x69605e5d5c 59 (P 0x7b726c) (P 0x7263)),(P 0x6a),(B 0x7b77726c69605e5b5a585551 77 (P 0x75) (P 0x73)),(P 0x72706b6963605e5d),(P 0x72706b6963605e5d),(P 0x6965)]]

theorem checkHp0_p15_50 : checkHp0Cert (15) 0x40900321860a0c14892102c804 50 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_50 = true := by rfl

def hp0Cert_p15_51 : List (List CertTree) :=
[[(P 0x6a),(P 0x6b64),(P 0x7d6e)]]

theorem checkHp0_p15_51 : checkHp0Cert (15) 0x40900321860a0c14892102c804 51 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_51 = true := by rfl

def hp0Cert_p15_57 : List (List CertTree) :=
[[]]

theorem checkHp0_p15_57 : checkHp0Cert (15) 0x40900321860a0c14892102c804 57 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_57 = true := by rfl

def hp0Cert_p15_59 : List (List CertTree) :=
[[(B 0x806d696360 77 (P 0x6c) (P 0x76726c)),(P 0x6c),(P 0x9d7e726f6c63605b5a),(P 0x747169),(P 0x6b),(P 0x6b),(P 0x726e6d6c69),(P 0x6c)]]

theorem checkHp0_p15_59 : checkHp0Cert (15) 0x40900321860a0c14892102c804 59 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_59 = true := by rfl

def hp0Cert_p15_65 : List (List CertTree) :=
[[(P 0x726d6b),(P 0x807a78726d696664605e5d),(P 0x72)]]

theorem checkHp0_p15_65 : checkHp0Cert (15) 0x40900321860a0c14892102c804 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [66,71,72,77,80,81,92,95,102] hp0Cert_p15_65 = true := by rfl

def hp0Cert_p15_66 : List (List CertTree) :=
[[]]

theorem checkHp0_p15_66 : checkHp0Cert (15) 0x40900321860a0c14892102c804 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [71,72,77,80,81,92,95,102] hp0Cert_p15_66 = true := by rfl

def hp0Cert_p15_71 : List (List CertTree) :=
[[(P 0x71),(P 0x78706f676663),(P 0x716f6d6a66)]]

theorem checkHp0_p15_71 : checkHp0Cert (15) 0x40900321860a0c14892102c804 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [72,77,80,81,92,95,102] hp0Cert_p15_71 = true := by rfl

def hp0Cert_p15_72 : List (List CertTree) :=
[]

theorem checkHp0_p15_72 : checkHp0Cert (15) 0x40900321860a0c14892102c804 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [77,80,81,92,95,102] hp0Cert_p15_72 = true := by rfl

def hp0Cert_p15_77 : List (List CertTree) :=
[[]]

theorem checkHp0_p15_77 : checkHp0Cert (15) 0x40900321860a0c14892102c804 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [80,81,92,95,102] hp0Cert_p15_77 = true := by rfl

def hp0Cert_p15_80 : List (List CertTree) :=
[[]]

theorem checkHp0_p15_80 : checkHp0Cert (15) 0x40900321860a0c14892102c804 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [81,92,95,102] hp0Cert_p15_80 = true := by rfl

def hp0Cert_p15_81 : List (List CertTree) :=
[]

theorem checkHp0_p15_81 : checkHp0Cert (15) 0x40900321860a0c14892102c804 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [92,95,102] hp0Cert_p15_81 = true := by rfl

def hp0Cert_p15_92 : List (List CertTree) :=
[]

theorem checkHp0_p15_92 : checkHp0Cert (15) 0x40900321860a0c14892102c804 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [95,102] hp0Cert_p15_92 = true := by rfl

def hp0Cert_p15_95 : List (List CertTree) :=
[[]]

theorem checkHp0_p15_95 : checkHp0Cert (15) 0x40900321860a0c14892102c804 95 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [102] hp0Cert_p15_95 = true := by rfl

def hp0Cert_p15_102 : List (List CertTree) :=
[]

theorem checkHp0_p15_102 : checkHp0Cert (15) 0x40900321860a0c14892102c804 102 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [] hp0Cert_p15_102 = true := by rfl

def hp1Cert_p17_0_9 : List CertTree :=
[]

theorem checkHp1_p17_0_9 : checkKAll (17) (26) 0 9 (Nat.land 0x48000000001240040040008201 (rangeMask 0 9)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (peelOutside (26) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_9 = true := by rfl

def hp1Cert_p17_0_15 : List CertTree :=
[]

theorem checkHp1_p17_0_15 : checkKAll (17) (32) 0 15 (Nat.land 0x48000000001240040040008201 (rangeMask 0 15)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (peelOutside (32) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_15 = true := by rfl

def hp1Cert_p17_0_30 : List CertTree :=
[]

theorem checkHp1_p17_0_30 : checkKAll (17) (47) 0 30 (Nat.land 0x48000000001240040040008201 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_30 = true := by rfl

def hp1Cert_p17_0_42 : List CertTree :=
[(P 0x7f7e766d6a67645e5b),(P 0x6f6c696764),(P 0x706d6a6967645e)]

theorem checkHp1_p17_0_42 : checkKAll (17) (59) 0 42 (Nat.land 0x48000000001240040040008201 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_42 = true := by rfl

def hp1Cert_p17_0_54 : List CertTree :=
[(B 0x7363615e5b5a58 15 (P 0x756f6757) (P 0x7c756757)),(P 0x8d7f786d6763615e5d5b58),(P 0x676663),(P 0x706c666463615e)]

theorem checkHp1_p17_0_54 : checkKAll (17) (71) 0 54 (Nat.land 0x48000000001240040040008201 (rangeMask 0 54)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_54 = true := by rfl

def hp1Cert_p17_0_57 : List CertTree :=
[(P 0x72706d6a67635e5b585755544f4e),(P 0x6a63605e),(P 0x8b7c6d6a67615e5b58554f4e4948)]

theorem checkHp1_p17_0_57 : checkKAll (17) (74) 0 57 (Nat.land 0x48000000001240040040008201 (rangeMask 0 57)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_57 = true := by rfl

def hp1Cert_p17_0_60 : List CertTree :=
[(B 0x737067645e5b58524f 15 (P 0x6f6d635a57) (P 0x76756d6a6351)),(P 0x76706d6a6764635e5b5852),(P 0x736d6c6967635e5d5b5a5857),(B 0x7c76706d676463615e5b58524f4e49 9 (P 0x4b) (P 0x784b)),(B 0x5e5b5854524f 9 (P 0x7b6da073706764) (P 0x978173706764))]

theorem checkHp1_p17_0_60 : checkKAll (17) (77) 0 60 (Nat.land 0x48000000001240040040008201 (rangeMask 0 60)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_60 = true := by rfl

def hp1Cert_p17_0_99 : List CertTree :=
[(B 0xd0c64f4c4645403c362e2b 30 (P 0x63605748cac17c5a54514b3f34) (B 0 15 (P 0x5852c0bbba5a5754514b3a3930) (B 0x5149433a39 54 (P 0xa0857f7875665a4e) (B 0x6158 60 (P 0x7069605b524b48) (P 0x6d67cfc17e757052))))),(B 0x544f4c4543403d3a393433 30 (B 0xc1bba56d5751493f 60 (P 0x605852) (P 0x7f7667)) (B 0xc151 60 (P 0xa375706d675e5b52) (B 0xbb756d675e52 54 (P 0x6f6661) (P 0x7f766658)))),(B 0x7c6d5b514f4c 60 (P 0x52) (P 0x7067)),(P 0x58524f4c49)]

theorem checkHp1_p17_0_99 : checkKAll (17) (116) 0 99 (Nat.land 0x48000000001240040040008201 (rangeMask 0 99)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 99)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_99 = true := by rfl

def hp1Cert_p17_0_102 : List CertTree :=
[(B 0x5e5b554f4c4643403d3c3a3634312e2b2a28211f 15 (P 0x514b45333024) (B 0x52493930 54 (P 0x585745) (P 0xd0b2726a45))),(P 0x6d635e544f4c4846454342403d3a3936343331),(B 0x7b5e5b584f4c49484643403d3a393634 54 (P 0x695745) (P 0x6a696745)),(P 0x5e5d5b584c4948464340),(P 0x58574e4c494846),(P 0x5b5a584f49484643),(P 0x5e5d5b584f4c4948464340),(B 0xbbac6d5e5a55544f4e45403f3d3a391b 9 (P 0x43) (P 0x6046))]

theorem checkHp1_p17_0_102 : checkKAll (17) (119) 0 102 (Nat.land 0x48000000001240040040008201 (rangeMask 0 102)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (17))))) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) hp1Cert_p17_0_102 = true := by rfl

def hp0Cert_p17_0 : List (List CertTree) := [hp1Cert_p17_0_9,hp1Cert_p17_0_15,hp1Cert_p17_0_30,hp1Cert_p17_0_42,hp1Cert_p17_0_54,hp1Cert_p17_0_57,hp1Cert_p17_0_60,hp1Cert_p17_0_99,hp1Cert_p17_0_102]

theorem checkHp0_p17_0 : checkHp0Cert (17) 0x48000000001240040040008201 0 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [9,15,30,42,54,57,60,99,102] hp0Cert_p17_0 = true := by
  unfold hp0Cert_p17_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p17_0_102 ?_
  rfl

def hp0Cert_p17_9 : List (List CertTree) :=
[[],[(P 0x786f6c6967)],[(P 0x817b7672706d6a67646361),(P 0x7572706f696766646160)],[(P 0x706f6a67),(P 0x6967)],[(P 0x7573706d676463615e5d58575552),(P 0x6c67666361),(P 0x73706f676463615e5a5552),(B 0x7e7673706a6764615e5855524e4b46 15 (P 0x817b75) (P 0x78635148))],[(B 0x8d7f7c73706a6764615e5b5852514e4c4b49 30 (P 0x57) (P 0x6f60)),(P 0x7e757269676461),(B 0x61 30 (P 0x7c7b756c696764) (B 0x8d817e7b73706f67 15 D (K 0))),(B 0x7f6a615b5852514e4b49 30 (P 0x6f6d6766635a57) (B 0xa0817c76706766 42 D (K 0x64))),(B 0x7f706764615b5a585552 30 (P 0x69) (B 0x69 42 (P 0x6c60) (P 0x8163605d)))],[(B 0x514f4c4b464543423d3c3a 42 (P 0x7b63605e5a54) (B 0 57 (P 0x6c63605e5d49) (B 0xbaaba27263 60 (B 0x7f695a 30 (P 0x48) (B 0 54 (P 0x66) (X 0 LeafCert.inExtraK0))) (P 0x706d5e5a)))),(B 0x615752514f4c4b49 57 (P 0x6c665d) (P 0x76a567))],[(B 0xb76d6a5e5855524f49464543423d3c3a3937363431302e2a2825 30 (P 0x5a33) (P 0x75665b)),(B 0x9c75614c464543423d3c3a373634 42 (P 0x64605e5d5a543f) (P 0x736d695e493f)),(P 0x645a544c46454342),(P 0x585552514e4c),(P 0x585552514e4c),(P 0x54),(B 0xc164554645433d3c3a37363431302b2a282725 15 (B 0x5eb763615854524f39 30 (P 0x5b33) (P 0x7566)) (P 0x5d5a524f4e4b483924))]]

theorem checkHp0_p17_9 : checkHp0Cert (17) 0x48000000001240040040008201 9 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [15,30,42,54,57,60,99,102] hp0Cert_p17_9 = true := by rfl

def hp0Cert_p17_15 : List (List CertTree) :=
[[],[(P 0x75726f6d6c6967666463)],[(P 0x7e787675706f6d6a69675e5d58),(P 0x7c7b76726d6c6a67666463615d58)],[(P 0x6d6c676663605e5d5a58575552),(P 0x7b76726c6a676663605e5d5a58575552),(P 0x6f6c6967615e5a58554e4c4b4948)],[(P 0x7f7e78767573706f6d6764615e5852),(P 0x76726d6c6a6967666463605b),(B 0x7f7c76706d6a67645e5b58524f4e4b49 30 (P 0x78756f5751) (P 0x756f6651)),(P 0x8b85817f7c7b7673706d6a67645e5b585552)],[(B 0xb75b4f43423d3a39 54 (B 0xbaa5786d61 60 (P 0x9c94857f766651) (B 0x7f7675706f666051 42 (P 0x63) (P 0x3f))) (B 0xc4b2a5786d61 60 (P 0x6f6a696052) (B 0x57ba9d757060 42 (P 0x735854) (P 0x817e58)))),(P 0x58),(B 0x7f7e7876706f6964605d 57 (P 0x7c) (K 0))],[(P 0x6d66635b585452514f4e4c4846454342),(P 0xaca67b6d5b5855524f4c494846454342),(P 0x5b5a55545251),(P 0x5b5a555452514f),(P 0xa6a0756d54524f4e48464543423f)]]

theorem checkHp0_p17_15 : checkHp0Cert (17) 0x48000000001240040040008201 15 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [30,42,54,57,60,99,102] hp0Cert_p17_15 = true := by rfl

def hp0Cert_p17_30 : List (List CertTree) :=
[[],[],[(P 0x787573726f67666361),(P 0x7875736d6a6766)],[(P 0x7c7b7672706c6a696766646361605e5d5a58575452514e4c),(B 0x977f7e7875706d67665d58575251 42 (X 0x7c7669645e LeafCert.inExtraK0) (P 0x6a6964635e)),(B 0x8e88857f7c7673706d6764615855524c49 54 (P 0x9a9778726f6657) (B 0x78514e45 42 (P 0x54) (P 0x635d5a)))],[(B 0x6d66635e54524f4c4842 60 (P 0x6f6a5b51) (P 0x6a6755ba7e75726c5b51)),(B 0x81726c635e5d 60 (P 0x5b) (P 0x66645b)),(P 0x5a585752)],[(B 0x61b1aeab81665e5b544c49484645 54 (P 0x6463574b) (P 0x6f6a6763574b)),(B 0x7c7366635e5b5754 60 (P 0x5d58) (P 0x6964)),(P 0x666361605b5a57555452),(P 0x6f6a6967635e5b5a5857555452),(P 0x7e72b7a5756f696663605d5a5754514f4e4845423f39)]]

theorem checkHp0_p17_30 : checkHp0Cert (17) 0x48000000001240040040008201 30 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [42,54,57,60,99,102] hp0Cert_p17_30 = true := by rfl

def hp0Cert_p17_42 : List (List CertTree) :=
[[],[(P 0x78767573706c6a69666461605e5d5a57555451)],[(P 0x7c7876757372706f6c6a6964),(B 0x8e85817f7b7673706d67645e5b5855524946 54 (P 0xa09a97947872665a574e4b48) (P 0x635145))],[(P 0x817e7b78726f666361605e5d5755544b),(P 0x817e766d6c6766635e5d575554),(P 0x666463605e5d5b58575554)],[(P 0x676461575554524c),(B 0x816f6c605e5d5a 60 (P 0x665b58) (X 0x7358 LeafCert.inExtraK0)),(P 0x6c6a6766635e5d5b5a),(B 0xa066605e5d5a57544f4c4b484645 54 (P 0x64615b52) (P 0x7e75726f6d69))]]

theorem checkHp0_p17_42 : checkHp0Cert (17) 0x48000000001240040040008201 42 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [54,57,60,99,102] hp0Cert_p17_42 = true := by rfl

def hp0Cert_p17_54 : List (List CertTree) :=
[[],[(K 0x706a6967666461605e5d5857555251)],[(P 0x706c696764),(P 0x78766f6a69646361605d5b5754),(P 0x706c696764)]]

theorem checkHp0_p17_54 : checkHp0Cert (17) 0x48000000001240040040008201 54 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [57,60,99,102] hp0Cert_p17_54 = true := by rfl

def hp0Cert_p17_57 : List (List CertTree) :=
[[],[],[(P 0x7b6c6a69676664635d5b5a),(P 0x7e6f6a6967666463605d5b5a)]]

theorem checkHp0_p17_57 : checkHp0Cert (17) 0x48000000001240040040008201 57 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [60,99,102] hp0Cert_p17_57 = true := by rfl

def hp0Cert_p17_60 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p17_60 : checkHp0Cert (17) 0x48000000001240040040008201 60 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [99,102] hp0Cert_p17_60 = true := by rfl

def hp0Cert_p17_99 : List (List CertTree) :=
[]

theorem checkHp0_p17_99 : checkHp0Cert (17) 0x48000000001240040040008201 99 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [102] hp0Cert_p17_99 = true := by rfl

def hp0Cert_p17_102 : List (List CertTree) :=
[]

theorem checkHp0_p17_102 : checkHp0Cert (17) 0x48000000001240040040008201 102 (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) [] hp0Cert_p17_102 = true := by rfl

def treeCert_p17 : List (List (List CertTree)) := [hp0Cert_p17_0,hp0Cert_p17_9,hp0Cert_p17_15,hp0Cert_p17_30,hp0Cert_p17_42,hp0Cert_p17_54,hp0Cert_p17_57,hp0Cert_p17_60,hp0Cert_p17_99,hp0Cert_p17_102]

theorem checkTree_p17 : checkForSCert (17) (inExtraK0 (17)) (inExtra (17)) (inLoss (17)) treeCert_p17 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(17 : Int))) = 0x48000000001240040040008201 := by rfl
  have hA : (Nat.land 0x48000000001240040040008201 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x48000000001240040040008201 = [0,9,15,30,42,54,57,60,99,102] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p17
  refine checkForSCertLoop_cons checkHp0_p17_0 ?_
  refine checkForSCertLoop_cons checkHp0_p17_9 ?_
  refine checkForSCertLoop_cons checkHp0_p17_15 ?_
  refine checkForSCertLoop_cons checkHp0_p17_30 ?_
  refine checkForSCertLoop_cons checkHp0_p17_42 ?_
  refine checkForSCertLoop_cons checkHp0_p17_54 ?_
  refine checkForSCertLoop_cons checkHp0_p17_57 ?_
  refine checkForSCertLoop_cons checkHp0_p17_60 ?_
  refine checkForSCertLoop_cons checkHp0_p17_99 ?_
  refine checkForSCertLoop_cons checkHp0_p17_102 ?_
  rfl

def hp1Cert_p18_11_99 : List CertTree :=
[(B 0x574e49 17 (P 0x635d5452514b) (P 0x6463af6652)),(P 0x5d57545251),(P 0x7159585655534a494846),(B 0x6f6c605d5754514e48463f3d 54 (P 0x63bfbbac8e7a74) (P 0x7f76746358)),(P 0x575554514e4c49464542),(P 0x5d5a5451),(P 0x5d555451),(P 0x605d5b5554514e),(B 0x6057514e48423d39 26 (P 0xa16f6c665446453a) (B 0x6c544946453a 47 (P 0x81786f695d5a) (B 0xafa7817369 59 (P 0x66) (P 0x5e)))),(P 0x605f585553504e443f)]

theorem checkHp1_p18_11_99 : checkKAll (18) (128) 11 99 (Nat.land 0x8108024000840808124224800 (rangeMask 11 99)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 99)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 99)) (18))))) (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) hp1Cert_p18_11_99 = true := by rfl

def hp0Cert_p18_11 : List (List CertTree) := [hp1Cert_p18_11_99]

theorem checkHp0_p18_11 : checkHp0Cert (18) 0x8108024000840808124224800 11 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [14,17,21,26,29,32,39,47,54,59,74,77,87,92,99] hp0Cert_p18_11 = true := by
  unfold hp0Cert_p18_11
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p18_11_99 ?_
  rfl

def hp0Cert_p18_14 : List (List CertTree) :=
[[(B 0xc75a5754524b484543424039343130 47 (P 0x7d70666151) (B 0xb370 54 (P 0xa49b9a77746663) (B 0x63b560 59 (P 0x74715d) (P 0x7f7269665d)))),(B 0xb5565352504c 77 (B 0xa6746e655f 29 (P 0x51) (P 0x60)) (P 0x6d67655f)),(B 0xbba16f6c5d57555451 29 (P 0x58524f4c) (B 0x6048 21 (P 0x53524c) (B 0x4c 39 (P 0x766b) (B 0 74 (P 0x6a52) (P 0x8e7e52))))),(B 0x43423f3d 26 (P 0x81726c66645d54514946) (B 0xb872635d 77 (P 0x817d78) (B 0 21 (P 0x6e65605f5649) (B 0xb3a66d604f 39 (B 0 74 (B 0 54 (B 0 59 (P 0x67666153) (X 0 (LeafCert.inExtraNotLoss 0 1 [(-49,-1),(-48,2),(-34,-3),(-33,-2),(-19,1),(-18,-2)]))) (B 0xbb62 59 (P 0x7f767566) (P 0x676661))) (P 0x61524944)) (B 0 74 (P 0x61524944) (B 0 54 (B 0xbb62 59 (P 0x76757066) (P 0x676661)) (B 0 59 (P 0x67666153) (P 0x7f767571)))))))),(P 0x6c6b65625b57524f4c),(P 0x5eb2979392817d635f5a57),(P 0x76716c65625b57524f4c),(P 0x60575351),(B 0xbb6c5d5554 29 (P 0x64635b585752514f) (B 0xb3a1a06f69605748 59 (P 0x7e76) (B 0x7e 74 (P 0x77) (P 0x5e)))),(P 0x6e66655f565352504c)]]

theorem checkHp0_p18_14 : checkHp0Cert (18) 0x8108024000840808124224800 14 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [17,21,26,29,32,39,47,54,59,74,77,87,92,99] hp0Cert_p18_14 = true := by rfl

def hp0Cert_p18_17 : List (List CertTree) :=
[[(P 0x696766615a5957524f4b),(B 0xbf4e46403d 29 (P 0x605d5a575452514b48) (B 0x575448 32 (P 0x6c6966635e5d5a52514b42) (B 0x4b 54 (P 0x997e7a746160) (B 0x63b57e6160 59 (P 0x5d5b) (P 0x6d58af69665d))))),(P 0x69665b5a5857555452514f4b),(B 0xa38075706966645a5754524f4b4645 47 D (P 0x63)),(P 0x7f7c776b665a5754524f4b),(P 0x615a555452),(P 0x5a),(P 0x66615e5a575655544f),(P 0x5f5b5a5754524f4b),(P 0x5d5a5857555452514f4b),(P 0x66655a575653524f)]]

theorem checkHp0_p18_17 : checkHp0Cert (18) 0x8108024000840808124224800 17 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [21,26,29,32,39,47,54,59,74,77,87,92,99] hp0Cert_p18_17 = true := by rfl

def hp0Cert_p18_21 : List (List CertTree) :=
[[(B 0x605958575653 59 (P 0x5f) (P 0x756f)),(B 0x595653 29 (B 0x6660585751 59 D (P 0x6f)) (P 0x666560585751))]]

theorem checkHp0_p18_21 : checkHp0Cert (18) 0x8108024000840808124224800 21 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [26,29,32,39,47,54,59,74,77,87,92,99] hp0Cert_p18_21 = true := by rfl

def hp0Cert_p18_26 : List (List CertTree) :=
[[(B 0x66605d575452514e 32 (P 0x785e4f) (P 0x6f635e5b4f)),(P 0x6c696663605d58575451),(P 0x605f5d),(B 0xa76f696058575554 59 (P 0x665b) (B 0x66 74 (P 0x7568) (P 0x5e))),(P 0x534f4e)]]

theorem checkHp0_p18_26 : checkHp0Cert (18) 0x8108024000840808124224800 26 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [29,32,39,47,54,59,74,77,87,92,99] hp0Cert_p18_26 = true := by rfl

def hp0Cert_p18_29 : List (List CertTree) :=
[[(P 0x726f69666361605d5a575452514f),(P 0x6562615e5c5b58575653),(P 0x5c5b5857),(P 0x60),(P 0x756f6c6664635e5d57555452514f4c),(P 0x6664605f565150)]]

theorem checkHp0_p18_29 : checkHp0Cert (18) 0x8108024000840808124224800 29 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [32,39,47,54,59,74,77,87,92,99] hp0Cert_p18_29 = true := by rfl

def hp0Cert_p18_32 : List (List CertTree) :=
[[(P 0x7877706b6665605e5c5a5754534f4c4b),(P 0x71706d696663605a5554514f),(P 0x696665605e5a),(P 0x776a6765605e5d5c5b5a58575554),(P 0x6665645e),(P 0x696665605e5d5a),(P 0x8d817e75726f6c696663605d5a5755514b494542),(P 0x504f4c4b)]]

theorem checkHp0_p18_32 : checkHp0Cert (18) 0x8108024000840808124224800 32 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [39,47,54,59,74,77,87,92,99] hp0Cert_p18_32 = true := by rfl

def hp0Cert_p18_39 : List (List CertTree) :=
[[(P 0x77706b666361605e5c5b565352),(P 0x706b666361605c5b),(P 0x6b6661605e),(P 0x6663)]]

theorem checkHp0_p18_39 : checkHp0Cert (18) 0x8108024000840808124224800 39 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [47,54,59,74,77,87,92,99] hp0Cert_p18_39 = true := by rfl

def hp0Cert_p18_47 : List (List CertTree) :=
[[(P 0x7874706b6663605e5b5a),(P 0x757469666463605e5d5b5a),(P 0x69),(P 0x756c69666463605e5d5b5a),(P 0x5f5e5b5a)]]

theorem checkHp0_p18_47 : checkHp0Cert (18) 0x8108024000840808124224800 47 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [54,59,74,77,87,92,99] hp0Cert_p18_47 = true := by rfl

def hp0Cert_p18_54 : List (List CertTree) :=
[[(P 0x7a6b6a676665626160)]]

theorem checkHp0_p18_54 : checkHp0Cert (18) 0x8108024000840808124224800 54 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [59,74,77,87,92,99] hp0Cert_p18_54 = true := by rfl

def hp0Cert_p18_59 : List (List CertTree) :=
[[(P 0x71706d6c6866),(P 0x6b676664605d),(P 0x6f6e)]]

theorem checkHp0_p18_59 : checkHp0Cert (18) 0x8108024000840808124224800 59 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [74,77,87,92,99] hp0Cert_p18_59 = true := by rfl

def hp0Cert_p18_74 : List (List CertTree) :=
[[(P 0x7d756f6d6c64),(P 0x6b)]]

theorem checkHp0_p18_74 : checkHp0Cert (18) 0x8108024000840808124224800 74 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [77,87,92,99] hp0Cert_p18_74 = true := by rfl

def hp0Cert_p18_77 : List (List CertTree) :=
[[]]

theorem checkHp0_p18_77 : checkHp0Cert (18) 0x8108024000840808124224800 77 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [87,92,99] hp0Cert_p18_77 = true := by rfl

def hp0Cert_p18_87 : List (List CertTree) :=
[]

theorem checkHp0_p18_87 : checkHp0Cert (18) 0x8108024000840808124224800 87 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [92,99] hp0Cert_p18_87 = true := by rfl

def hp0Cert_p18_92 : List (List CertTree) :=
[]

theorem checkHp0_p18_92 : checkHp0Cert (18) 0x8108024000840808124224800 92 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [99] hp0Cert_p18_92 = true := by rfl

def hp0Cert_p18_99 : List (List CertTree) :=
[]

theorem checkHp0_p18_99 : checkHp0Cert (18) 0x8108024000840808124224800 99 (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) [] hp0Cert_p18_99 = true := by rfl

def treeCert_p18 : List (List (List CertTree)) := [hp0Cert_p18_11,hp0Cert_p18_14,hp0Cert_p18_17,hp0Cert_p18_21,hp0Cert_p18_26,hp0Cert_p18_29,hp0Cert_p18_32,hp0Cert_p18_39,hp0Cert_p18_47,hp0Cert_p18_54,hp0Cert_p18_59,hp0Cert_p18_74,hp0Cert_p18_77,hp0Cert_p18_87,hp0Cert_p18_92,hp0Cert_p18_99]

theorem checkTree_p18 : checkForSCert (18) (inExtraK0 (18)) (inExtra (18)) (inLoss (18)) treeCert_p18 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(18 : Int))) = 0x8108024000840808124224800 := by rfl
  have hA : (Nat.land 0x8108024000840808124224800 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x8108024000840808124224800 = [11,14,17,21,26,29,32,39,47,54,59,74,77,87,92,99] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p18
  refine checkForSCertLoop_cons checkHp0_p18_11 ?_
  refine checkForSCertLoop_cons checkHp0_p18_14 ?_
  refine checkForSCertLoop_cons checkHp0_p18_17 ?_
  refine checkForSCertLoop_cons checkHp0_p18_21 ?_
  refine checkForSCertLoop_cons checkHp0_p18_26 ?_
  refine checkForSCertLoop_cons checkHp0_p18_29 ?_
  refine checkForSCertLoop_cons checkHp0_p18_32 ?_
  refine checkForSCertLoop_cons checkHp0_p18_39 ?_
  refine checkForSCertLoop_cons checkHp0_p18_47 ?_
  refine checkForSCertLoop_cons checkHp0_p18_54 ?_
  refine checkForSCertLoop_cons checkHp0_p18_59 ?_
  refine checkForSCertLoop_cons checkHp0_p18_74 ?_
  refine checkForSCertLoop_cons checkHp0_p18_77 ?_
  refine checkForSCertLoop_cons checkHp0_p18_87 ?_
  refine checkForSCertLoop_cons checkHp0_p18_92 ?_
  refine checkForSCertLoop_cons checkHp0_p18_99 ?_
  rfl

end Gk04
