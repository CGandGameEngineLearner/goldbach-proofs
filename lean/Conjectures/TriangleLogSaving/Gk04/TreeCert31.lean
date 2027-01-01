import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p14_0_21 : List CertTree :=
[(P 0x7675)]

theorem checkHp1_p14_0_21 : checkKAll (14) (35) 0 21 (Nat.land 0x241000201041208000040208001 (rangeMask 0 21)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_21 = true := by rfl

def hp1Cert_p14_0_30 : List CertTree :=
[]

theorem checkHp1_p14_0_30 : checkKAll (14) (44) 0 30 (Nat.land 0x241000201041208000040208001 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_30 = true := by rfl

def hp1Cert_p14_0_51 : List CertTree :=
[(P 0x6d6a6764),(P 0x67),(P 0x67)]

theorem checkHp1_p14_0_51 : checkKAll (14) (65) 0 51 (Nat.land 0x241000201041208000040208001 (rangeMask 0 51)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_51 = true := by rfl

def hp1Cert_p14_0_57 : List CertTree :=
[(P 0x8d7f7b766d67645e5b5855),(P 0x6967665e5d5b),(P 0x6463),(P 0x786d6c675e5d5b5857554c)]

theorem checkHp1_p14_0_57 : checkKAll (14) (71) 0 57 (Nat.land 0x241000201041208000040208001 (rangeMask 0 57)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_57 = true := by rfl

def hp1Cert_p14_0_60 : List CertTree :=
[(P 0x76706f6a67605b5857555251),(P 0x6663605b5a585755),(P 0x7f73726d69675b5a58575552514c),(P 0x7f706a67645e5b5855524c4645)]

theorem checkHp1_p14_0_60 : checkKAll (14) (74) 0 60 (Nat.land 0x241000201041208000040208001 (rangeMask 0 60)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_60 = true := by rfl

def hp1Cert_p14_0_66 : List CertTree :=
[(P 0x63605e),(P 0x63605e),(P 0x726c67635e5d5a5857),(B 0x5b58 21 (P 0x8d7f69) (P 0x6360a370))]

theorem checkHp1_p14_0_66 : checkKAll (14) (80) 0 66 (Nat.land 0x241000201041208000040208001 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_66 = true := by rfl

def hp1Cert_p14_0_72 : List CertTree :=
[(P 0x918d7f766d675d5855514f4e4c46),(P 0x6966645b5855514f4e4c),(P 0xa08a7e7b706c58),(P 0x6966645b5855514f4e4c),(P 0x918d7f766d675d5855514f4e4c46),(P 0x72706a5b5855524f4c46),(B 0x6d675e584f4c46403d 60 (P 0x605b5a55524e4842) (B 0xac5a4e4842 21 (P 0x645b55) (B 0x69 30 (B 0x64 15 D (B 0 51 D (B 0 57 D (X 0 LeafCert.inExtraK0)))) (P 0x7864))))]

theorem checkHp1_p14_0_72 : checkKAll (14) (86) 0 72 (Nat.land 0x241000201041208000040208001 (rangeMask 0 72)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_72 = true := by rfl

def hp1Cert_p14_0_81 : List CertTree :=
[(B 0x635a5754514f4e 30 D (P 0x6a)),(P 0x726c5e5d57),(B 0x635a5754514f4e 30 D (P 0x6a)),(B 0x5857514f4e4b48 21 (P 0x615b55) (P 0x6963aca6a361))]

theorem checkHp1_p14_0_81 : checkKAll (14) (95) 0 81 (Nat.land 0x241000201041208000040208001 (rangeMask 0 81)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_81 = true := by rfl

def hp1Cert_p14_0_96 : List CertTree :=
[(B 0x6f514e4b48 21 (B 0xac615a 30 D (B 0 66 D (P 0x55))) (P 0x5a544c)),(B 0xb4615248403f3d3a3937 72 (P 0x6967665d584e) (B 0x6636 30 (P 0x6d6a5b5546) (B 0x9375 57 (P 0x5e5d) (P 0x96907e)))),(B 0x554e4c4846403f3d 15 (P 0x645e544f) (P 0x645e5b544f)),(P 0x7c72514e4c),(P 0x574f4c48),(P 0x9c937e554e4c4846403f3d),(P 0x67665d58524e4c48403d3a3937),(B 0x6f514e4b48 21 (B 0xac615a 30 D (B 0 51 D (B 0 66 D (P 0x6a)))) (P 0x5a544c))]

theorem checkHp1_p14_0_96 : checkKAll (14) (110) 0 96 (Nat.land 0x241000201041208000040208001 (rangeMask 0 96)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 96)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 96)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_96 = true := by rfl

def hp1Cert_p14_0_102 : List CertTree :=
[(B 0x49403f3a37363130 21 (B 0x4e4c453d 81 (B 0x635d544633 60 (P 0x5a575148) (B 0 57 (P 0x605a57) (B 0x5a57 30 (B 0 72 (P 0x514b) (P 0x513c)) (P 0x756f)))) (B 0x6133 66 (P 0x584fba635442) (B 0xac695542 57 (P 0x674f) (P 0x67b16a)))) (B 0 81 (B 0x614e4c453d33 60 (P 0x75706c5d5b) (P 0x6f5b5a575148)) (B 0x3d33 60 (P 0x6d605b58525148) (B 0 57 (P 0x917f7b7661574e) (B 0 66 (B 0x6a5b5a4e4c464542 51 (P 0x7c6451) (P 0xa26451)) (B 0x5d5a4e4c42 51 (P 0x786a646051) (B 0x6d51 72 (B 0 30 (P 0xbaac9c72) (P 0x7e73727064)) (B 0xba7f 30 (P 0x645554) (P 0x635554))))))))),(B 0x614c49403f3d3a3736 60 (P 0x94937b75706f5b5a48) (P 0x67584fbbbaac7f705b5a)),(B 0x5849 60 (P 0x52) (P 0x706c64)),(B 0xa87c49 30 (P 0x4e) (P 0x4e)),(B 0x5849 60 (P 0x52) (B 0xb27e736c64 66 (B 0x4c 21 D (B 0 51 D (B 0 57 D (X 0 LeafCert.inExtraK0)))) (P 0x544c))),(B 0x614c49403f3d3a3736 51 (P 0x6758554f46) (B 0x9975 60 (P 0x6f6d5b5a) (B 0xba705b5a 57 (P 0x5e5d) (P 0x6a69)))),(B 0x66605251423d3c3a372a28 15 (B 0x4e4c4b46403f 21 (B 0 30 D (B 0 51 D (B 0 66 D (B 0 72 D (B 0 57 (P 0x6c) (B 0 60 (P 0x78) (B 0 81 (K 0) (P 0x54)))))))) (P 0x5a)) (B 0x3f 51 (P 0x6361bbb5b264) (B 0 81 (P 0x6f614e4b) (B 0 21 (B 0xbb614b 60 (P 0xaba6a56d) (B 0x5a 57 (P 0x706f5e) (B 0xb4706f 66 D (P 0x69)))) (B 0x63bb614c4b46 60 (B 0x5a 57 (P 0x5d) (B 0 72 (B 0 30 (P 0x4e) (B 0 66 (X 0 LeafCert.inExtraK0) (P 0x54))) (P 0x6c))) (P 0x645a))))))]

theorem checkHp1_p14_0_102 : checkKAll (14) (116) 0 102 (Nat.land 0x241000201041208000040208001 (rangeMask 0 102)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_102 = true := by rfl

def hp1Cert_p14_0_105 : List CertTree :=
[(B 0x524943403d3a3736312e2b2825 81 (P 0x9376705e58554f3c2a) (B 0x2a 66 (P 0x57554b464239) (B 0 51 (P 0x6a63be4b4846) (B 0 72 (P 0x7f72635a5833) (B 0x5833 57 (B 0xbaafa57f42 21 (P 0x4b3c27) (P 0x4b3c27)) (B 0x61b4a56f605142 60 (B 0x3f 30 (B 0x764e 21 (P 0x27) (X 0 LeafCert.inExtraK0)) (P 0x5d4e30)) (P 0x76674e3f))))))),(B 0xa86a615b524c494643403d3c3a3736312e2d2b28 51 D (B 0x7c 30 D (B 0x30 60 (P 0x3f) (B 0x7e 66 (P 0x39) (B 0x6d 57 (P 0x42) (B 0 72 (P 0x33) (B 0 81 (P 0x2a) (K 0)))))))),(B 0x55524c494643403d3a373631 57 (P 0x4b42) (P 0x997b766f645842)),(P 0x4846),(P 0x4c4b4643),(P 0x4e4c49464340),(P 0x9c7f72585552514c494643403d3c3a3736),(P 0x6d67645e5855524f4c494643403d3c3a37312e2d2b),(P 0x57514b4948454342241c),(B 0x43423d3a373618 96 (P 0x5754514e4b4845403f3c39) (B 0x52403c 21 (P 0x4e4c4b453f) (B 0x4c 81 (P 0x4f4b453f) (P 0xa3615b4b))))]

theorem checkHp1_p14_0_105 : checkKAll (14) (119) 0 105 (Nat.land 0x241000201041208000040208001 (rangeMask 0 105)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_0_105 = true := by rfl

def hp0Cert_p14_0 : List (List CertTree) := [hp1Cert_p14_0_21,hp1Cert_p14_0_30,hp1Cert_p14_0_51,hp1Cert_p14_0_57,hp1Cert_p14_0_60,hp1Cert_p14_0_66,hp1Cert_p14_0_72,hp1Cert_p14_0_81,hp1Cert_p14_0_96,hp1Cert_p14_0_102,hp1Cert_p14_0_105]

theorem checkHp0_p14_0 : checkHp0Cert (14) 0x241000201041208000040208001 0 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [15,21,30,51,57,60,66,72,81,96,102,105] hp0Cert_p14_0 = true := by
  unfold hp0Cert_p14_0
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_0_105 ?_
  rfl

def hp1Cert_p14_15_21 : List CertTree :=
[]

theorem checkHp1_p14_15_21 : checkKAll (14) (50) 15 21 (Nat.land 0x241000201041208000040208001 (rangeMask 15 21)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_21 = true := by rfl

def hp1Cert_p14_15_30 : List CertTree :=
[(P 0x7e787675726f6c6764)]

theorem checkHp1_p14_15_30 : checkKAll (14) (59) 15 30 (Nat.land 0x241000201041208000040208001 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_30 = true := by rfl

def hp1Cert_p14_15_51 : List CertTree :=
[(P 0x76706d6a67)]

theorem checkHp1_p14_15_51 : checkKAll (14) (80) 15 51 (Nat.land 0x241000201041208000040208001 (rangeMask 15 51)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_51 = true := by rfl

def hp1Cert_p14_15_57 : List CertTree :=
[(P 0x978e7c76736d6a67645e5b5a55514e4c),(P 0x9d967b767372706f67645d55),(P 0x726d6a676664605e5b5a5755514e4c)]

theorem checkHp1_p14_15_57 : checkKAll (14) (86) 15 57 (Nat.land 0x241000201041208000040208001 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_57 = true := by rfl

def hp1Cert_p14_15_60 : List CertTree :=
[(B 0x76706a6764615b5a554f4b4946 30 (P 0x7875736f6c5d) (P 0x9a7e7c75736f4e)),(X 0xa376736f6c676463605b575554524f LeafCert.inExtraK0),(P 0x967f7c7876726d6967665b514f4b49),(B 0xa67f67645e5b55524946 51 (P 0x6c69575148) (B 0x786c635148 21 (P 0x736d664b) (P 0x706a694b45)))]

theorem checkHp1_p14_15_60 : checkKAll (14) (89) 15 60 (Nat.land 0x241000201041208000040208001 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_60 = true := by rfl

def hp1Cert_p14_15_66 : List CertTree :=
[(P 0x61605d),(P 0x6a666463605e5d),(P 0x70666463605e5d),(P 0x6f645bab766c676663605e5a5751),(P 0x72706f696663605d)]

theorem checkHp1_p14_15_66 : checkKAll (14) (95) 15 66 (Nat.land 0x241000201041208000040208001 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_66 = true := by rfl

def hp1Cert_p14_15_72 : List CertTree :=
[(B 0x6d676158554f4c49463f 60 (P 0x7e7c76706a5d5a57514842) (P 0x8b7e7c767372706a645d5b42)),(P 0xa09d9c907e7b7675726f6c675d58554f4e4946),(B 0x7867645d584f 30 (P 0x767573706c6a6054) (B 0x7f75736c605b 21 D (K 0))),(B 0x9d8a7b73726f6c67645d5855544f4e4946 21 (P 0x5751) (P 0x51)),(B 0x6758524f4946 21 (P 0x7e7673706a64615b555148) (B 0x705b55 57 (P 0xa68d7f6c6a645d51) (P 0x786c696360a97b5d51))),(B 0x6d6758554f4c49463f 30 (P 0xa6a37e7c7b756a645b) (B 0xaf75 60 (P 0x7e7c76705b4b) (B 0x7e706a5d5b5a4b 51 D (B 0x63 57 D (K 0)))))]

theorem checkHp1_p14_15_72 : checkKAll (14) (101) 15 72 (Nat.land 0x241000201041208000040208001 (rangeMask 15 72)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_72 = true := by rfl

def hp1Cert_p14_15_81 : List CertTree :=
[(B 0xb16155524c4946403a39 51 (P 0x8b7c76706a67645e5b) (B 0 57 (P 0x8b887f7e7c76706a67645e5b) (B 0 72 (B 0x8b7e7c67645e5b58543f 30 D (P 0x6c)) (B 0x67544e3f36 60 (B 0xa6a59d7f5d4b48 30 (P 0x6c66) (P 0x6a66)) (P 0xa59d8b7c705d5a48))))),(P 0x60),(B 0x726d64605d5b5a57514f4e4c 30 D (K 0)),(P 0x766c605e5b574f),(B 0x614f494846 30 (P 0x7573706f66645e5d5b55) (B 0x55 57 (B 0x8d7e7b766f6c5e574e45 51 D (X 0 LeafCert.inExtraK0)) (P 0xa09d8d7c706f675e574e))),(P 0x60),(B 0xb167615d584c4948463f3d3a39 57 (P 0x918d7c7b66645e5b55) (B 0 30 (P 0x66645e5b55544e) (B 0xbe665e 60 (P 0x7c72706f6c604b) (B 0x6f6c5b4b 66 D (B 0x55 51 (K 0x5a54) (K 0x5a54))))))]

theorem checkHp1_p14_15_81 : checkKAll (14) (110) 15 81 (Nat.land 0x241000201041208000040208001 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_81 = true := by rfl

def hp1Cert_p14_15_96 : List CertTree :=
[(B 0xb4ab756660524e4b4948 81 (P 0x5d5a54) (B 0x615a 72 (P 0x7b5d) (P 0x645d))),(P 0x605b555452),(P 0x5a),(P 0x605d5a52),(P 0x605b555452)]

theorem checkHp1_p14_15_96 : checkKAll (14) (125) 15 96 (Nat.land 0x241000201041208000040208001 (rangeMask 15 96)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_96 = true := by rfl

def hp1Cert_p14_15_102 : List CertTree :=
[(B 0xb452403f3a3736 30 (B 0xaba27566605d5a4e4b45423c 72 D (P 0x64)) (B 0x4e49 81 (B 0x5554bab17566615b484542 72 D (P 0x5d)) (B 0xb57cbaacab75615b4f42 72 (B 0x5d 51 D (P 0x78)) (P 0x645d)))),(B 0x4e3f3a 21 (B 0xa86c665d4c 81 D (P 0x5a)) (B 0x42403c 81 (P 0x5a55544f4c4b46) (B 0x4f 72 (B 0x6c5d58 66 (B 0x7e55ba6a 51 (P 0x6d69) (P 0x5e5a)) (B 0 51 (P 0x5e5a554c) (B 0 57 (B 0 60 (X 0x6760 (LeafCert.inExtraNotLoss 0x100010004000c000800000000 2 [(-52,-3),(-37,1),(-36,-1)])) (P 0x9c918e7f76706752)) (B 0xba61 60 (P 0x7e7673727067) (P 0x7e726f676360))))) (B 0xb7a36c58 51 (B 0x7c5446 60 (P 0x88827f73) (P 0x9d7e7364)) (B 0 66 (P 0x64635e5a544c46) (B 0x4c 57 (B 0xba7661 60 (P 0x73726f63) (P 0x646360)) (B 0 60 (P 0x6f676052) (P 0x7e73727060)))))))),(P 0x645e5d514946),(P 0x645e5d514946),(B 0xb19a67584942 21 (P 0x5a554c46) (B 0x7b5dbab4aba561 51 (P 0x6a64) (B 0 66 (P 0x6a6454) (P 0x5a5445)))),(B 0x49423d3a 21 (P 0xa6756160484645) (B 0x61554f4c4640 72 (B 0xc167645e5d5b58 51 (P 0x6a) (B 0 66 (P 0x45) (P 0x5a5445))) (B 0x3f 66 (P 0x8d7f7e7570665b) (B 0 51 (P 0x7f7875705e5b545145) (B 0x695e5445 60 (B 0x6f6c 57 (P 0x605b4e4b) (P 0x604b)) (B 0x997c 57 (X 0x737063604b LeafCert.inExtraK0) (P 0x70635b4e4b))))))),(B 0xb7b4a07566615a524b4642393736 30 (P 0x55544e) (B 0x554e 72 (P 0x7b5d) (P 0x645d)))]

theorem checkHp1_p14_15_102 : checkKAll (14) (131) 15 102 (Nat.land 0x241000201041208000040208001 (rangeMask 15 102)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_102 = true := by rfl

def hp1Cert_p14_15_105 : List CertTree :=
[(B 0x5a514c4b4946 30 (P 0x665d58554e) (B 0x554e 96 (P 0x524f48) (P 0x5b544f))),(B 0x55524c4943403f3a373633 81 (P 0x57514f39) (B 0x4f 51 (P 0xa09a755b4645) (B 0x5b45 60 (B 0x6c645d4e 57 (P 0x60) (B 0xba736f 66 (P 0x48) (B 0 72 D (K 0)))) (P 0x766f6c645d4e)))),(P 0x57524f4c4946),(P 0x5552514c),(P 0x5a5855524f4c494643),(B 0x524c4943403f3c3a37332e2b 30 (P 0x6660575554514e4b484542) (B 0x554630 66 (P 0x6664615e48) (B 0x6648 72 (P 0x605d5b4f) (B 0x58 81 (P 0x5739) (B 0x544f42 57 (P 0x4b) (B 0x614b 51 (B 0x6a 60 (P 0x57) (X 0 LeafCert.inExtraK0)) (P 0x5745))))))),(B 0x5143423f3c 21 (P 0x5d5a57544e4bbb64463d) (B 0x4c45 81 (P 0x5d5a57544e4b) (B 0xae5a57 96 (P 0x6663605d4e4b4840) (B 0x4b40 60 (P 0xa09f7b6c) (P 0xa09f6c)))))]

theorem checkHp1_p14_15_105 : checkKAll (14) (134) 15 105 (Nat.land 0x241000201041208000040208001 (rangeMask 15 105)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_15_105 = true := by rfl

def hp0Cert_p14_15 : List (List CertTree) := [hp1Cert_p14_15_21,hp1Cert_p14_15_30,hp1Cert_p14_15_51,hp1Cert_p14_15_57,hp1Cert_p14_15_60,hp1Cert_p14_15_66,hp1Cert_p14_15_72,hp1Cert_p14_15_81,hp1Cert_p14_15_96,hp1Cert_p14_15_102,hp1Cert_p14_15_105]

theorem checkHp0_p14_15 : checkHp0Cert (14) 0x241000201041208000040208001 15 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [21,30,51,57,60,66,72,81,96,102,105] hp0Cert_p14_15 = true := by
  unfold hp0Cert_p14_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_15_105 ?_
  rfl

def hp1Cert_p14_21_60 : List CertTree :=
[(P 0x706d6c6a69666463615d5b5a5755),(P 0x76706c6a69666463615d5b5a5755),(P 0x6d605e514f)]

theorem checkHp1_p14_21_60 : checkKAll (14) (95) 21 60 (Nat.land 0x241000201041208000040208001 (rangeMask 21 60)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_21_60 = true := by rfl

def hp1Cert_p14_21_66 : List CertTree :=
[(B 0x6a615b554f4846 51 (P 0x8b88857f7e7c7673706d5e) (B 0x7c6d57 30 (P 0x72706c66635e5d5a) (P 0xa39d887b756454)))]

theorem checkHp1_p14_21_66 : checkKAll (14) (101) 21 66 (Nat.land 0x241000201041208000040208001 (rangeMask 21 66)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_21_66 = true := by rfl

def hp1Cert_p14_21_72 : List CertTree :=
[(B 0x9a7b75736d6a6764615b5855524f4c45403d 57 (P 0x7f6f5d42) (P 0x5d4e42)),(B 0x7c76706a67615b58554f4c4540 57 (P 0x726f6c645d42) (P 0x7e73726f63605d574e42)),(B 0x6155524f 30 (P 0x7875706d6a67645b585445) (B 0x67585445 51 (P 0x75706d6a6664) (B 0x9d75706a6664 60 (P 0x725d5b) D)))]

theorem checkHp1_p14_21_72 : checkKAll (14) (107) 21 72 (Nat.land 0x241000201041208000040208001 (rangeMask 21 72)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_21_72 = true := by rfl

def hp1Cert_p14_21_81 : List CertTree :=
[(P 0x9a96947c75736d64615e5b5855524f4e4c4640),(B 0xa5706155544c 51 (P 0x7f7c766f6d645e4f) (P 0x6f9c9a7f7c756d)),(B 0x6155524645 30 (P 0x917e7b706a635e5b544f) (B 0x4f 51 (P 0x7f7e7066635751) (B 0x66635751 57 (P 0x5d5b) (P 0x7f73726a5e)))),(P 0x9a96947e7c736d64615e5b585554524f4e4c464540)]

theorem checkHp1_p14_21_81 : checkKAll (14) (116) 21 81 (Nat.land 0x241000201041208000040208001 (rangeMask 21 81)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_21_81 = true := by rfl

def hp1Cert_p14_21_96 : List CertTree :=
[(B 0xa5645e5d5855 60 (P 0x61) D),(P 0xac7f706d6a63615e5a5552514f4c4846),(P 0x4e4c),(P 0xac7f706d6a63615e5a5552514f4c4846),(P 0x6664635d5b585554524f4c),(B 0x7c756655524c484642403937 60 (B 0x6f61 57 (B 0x7f70976aa57e 72 (P 0x3f) (P 0x5a)) (P 0x4b)) D)]

theorem checkHp1_p14_21_96 : checkKAll (14) (131) 21 96 (Nat.land 0x241000201041208000040208001 (rangeMask 21 96)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_21_96 = true := by rfl

def hp1Cert_p14_21_102 : List CertTree :=
[(B 0xab645e5854524f4e4c4b494642403d 81 (B 0x5a48 57 D (B 0 60 (P 0x6f) (B 0 66 D (B 0 72 (B 0 51 (K 0) (P 0x63)) (P 0x6c))))) (P 0x7b736c61)),(P 0x605a545251),(P 0x5a57),(P 0x5a57),(P 0x605a545251),(B 0x616054524e4c4948 60 (P 0x58) (P 0x6d5b)),(B 0x666052 51 (P 0x69644c) (B 0 72 (P 0x70615d4c) (B 0 30 (B 0x645d5b55544f4e 60 D (P 0x6c)) (P 0x6463615d55544e))))]

theorem checkHp1_p14_21_102 : checkKAll (14) (137) 21 102 (Nat.land 0x241000201041208000040208001 (rangeMask 21 102)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_21_102 = true := by rfl

def hp1Cert_p14_21_105 : List CertTree :=
[(B 0x5b5855545251 51 (P 0x64) (B 0 57 (B 0 66 (P 0x7c) (B 0 60 (P 0x6d) D)) (P 0x6a))),(B 0x6457 57 (P 0x5e) (P 0x605a52)),(P 0x5a58),(P 0x57),(P 0x615d5a5751),(P 0xa8a29a755754514b49),(P 0x5d5b5855545251),(B 0x5143423f3d3c 30 (P 0x605d5a5857544e4c4b) (B 0x4e49403a 96 (P 0x5d5a5755544f4c4b) (B 0x4b45 72 (B 0x7b67 51 (P 0x755d4f) (P 0x605d4f4c)) (P 0x7baca9a6a09d9a69675d))))]

theorem checkHp1_p14_21_105 : checkKAll (14) (140) 21 105 (Nat.land 0x241000201041208000040208001 (rangeMask 21 105)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_21_105 = true := by rfl

def hp0Cert_p14_21 : List (List CertTree) := [hp1Cert_p14_21_60,hp1Cert_p14_21_66,hp1Cert_p14_21_72,hp1Cert_p14_21_81,hp1Cert_p14_21_96,hp1Cert_p14_21_102,hp1Cert_p14_21_105]

theorem checkHp0_p14_21 : checkHp0Cert (14) 0x241000201041208000040208001 21 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [30,51,57,60,66,72,81,96,102,105] hp0Cert_p14_21 = true := by
  unfold hp0Cert_p14_21
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_21_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_21_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_21_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_21_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_21_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_21_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_21_105 ?_
  rfl

def hp1Cert_p14_30_60 : List CertTree :=
[(P 0x69666463605e5d5a58),(P 0x7f76706f6c6a676463)]

theorem checkHp1_p14_30_60 : checkKAll (14) (104) 30 60 (Nat.land 0x241000201041208000040208001 (rangeMask 30 60)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_30_60 = true := by rfl

def hp1Cert_p14_30_66 : List CertTree :=
[(B 0x7e706a645e584f4c494846 51 (P 0x9a948e887f7b7675736d) (P 0x887f7c76756d6654))]

theorem checkHp1_p14_30_66 : checkKAll (14) (110) 30 66 (Nat.land 0x241000201041208000040208001 (rangeMask 30 66)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_30_66 = true := by rfl

def hp1Cert_p14_30_72 : List CertTree :=
[(B 0x706f6c6a 57 (B 0x67 51 D (X 0 LeafCert.inExtraK0)) (P 0x7267)),(B 0x5e5b584c494645 60 (B 0x7e6cb2aca6a0759a7b9670 57 (P 0x4b) (B 0x726f67 51 (P 0x57) (K 0))) D)]

theorem checkHp1_p14_30_72 : checkKAll (14) (116) 30 72 (Nat.land 0x241000201041208000040208001 (rangeMask 30 72)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_30_72 = true := by rfl

def hp1Cert_p14_30_81 : List CertTree :=
[(P 0x605e),(P 0x6f6a6964615e5b),(P 0x6f696361),(B 0x6764615e5b5857554f 60 (B 0x6f6c6a 51 (P 0x5a) (B 0 57 (P 0x5d) (B 0 66 D (X 0 LeafCert.inExtraK0)))) D)]

theorem checkHp1_p14_30_81 : checkKAll (14) (125) 30 81 (Nat.land 0x241000201041208000040208001 (rangeMask 30 81)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_30_81 = true := by rfl

def hp1Cert_p14_30_96 : List CertTree :=
[(P 0x645d5b5a585755544f4e4b),(P 0x6c605e5d5b5a585554524f4e),(B 0x756c69665e5b584f4e4b48 66 (P 0x7c) (B 0xac726a 60 (P 0x604c) D)),(B 0x5e5d5b5855524f4e4c 51 (P 0x6051) (B 0x64 60 (P 0x8d887c) D))]

theorem checkHp1_p14_30_96 : checkKAll (14) (140) 30 96 (Nat.land 0x241000201041208000040208001 (rangeMask 30 96)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_30_96 = true := by rfl

def hp1Cert_p14_30_102 : List CertTree :=
[(B 0x5b4f4c4946 57 (P 0x7c76706a69605a544b) (B 0x706055 66 (B 0x8d887f7e6a5e54 60 (B 0 72 D (P 0x4e)) (P 0x63)) (B 0x695e54 60 (B 0 72 (P 0x736f6a5a4e) (X 0x78736f6c67 LeafCert.inExtraK0)) (B 0x7c 72 (P 0x6f6c635a) (P 0x736a635a4e))))),(B 0x61605d 51 (P 0x6a) (B 0x70 66 D (B 0x7869 60 (B 0x7f76 72 (P 0x6358) (X 0x58 LeafCert.inExtraK0)) (P 0x998e7f76)))),(P 0x96918d7e7c706d6c67605d5855),(P 0x887e736fa29c706c67605d5855),(B 0x755b4f4c4946 57 (P 0x857c76706a695a544b) (B 0x7055 66 (B 0x7f7e6a5e54 72 (P 0x69) (P 0x9d9778)) (B 0x695e54 60 (B 0 72 (P 0x736f6a5a4e) (P 0x7f78736f6c67)) (B 0x7c 72 (X 0x736f6a635a LeafCert.inExtraK0) (P 0x736a635a4e))))),(P 0x977ca5a29c75615855524f4c494642403c3a)]

theorem checkHp1_p14_30_102 : checkKAll (14) (146) 30 102 (Nat.land 0x241000201041208000040208001 (rangeMask 30 102)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_30_102 = true := by rfl

def hp1Cert_p14_30_105 : List CertTree :=
[(P 0x665b5855524f4c4946),(P 0xaba8a59f6f696360524f),(P 0x6c64616055524f),(P 0x6663605d5a5751),(P 0x6f66635a585755545251),(B 0xb76c63605d5a5754514e4b464543423f36 96 D (B 0x6f66 57 (P 0x6752) (P 0x7b52)))]

theorem checkHp1_p14_30_105 : checkKAll (14) (149) 30 105 (Nat.land 0x241000201041208000040208001 (rangeMask 30 105)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (14))))) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) hp1Cert_p14_30_105 = true := by rfl

def hp0Cert_p14_30 : List (List CertTree) := [hp1Cert_p14_30_60,hp1Cert_p14_30_66,hp1Cert_p14_30_72,hp1Cert_p14_30_81,hp1Cert_p14_30_96,hp1Cert_p14_30_102,hp1Cert_p14_30_105]

theorem checkHp0_p14_30 : checkHp0Cert (14) 0x241000201041208000040208001 30 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [51,57,60,66,72,81,96,102,105] hp0Cert_p14_30 = true := by
  unfold hp0Cert_p14_30
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_30_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_30_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_30_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_30_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_30_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_30_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p14_30_105 ?_
  rfl

def hp0Cert_p14_51 : List (List CertTree) :=
[[(P 0x7573726d666463615e)],[(P 0x766c67665d5b)],[(B 0x7c7b706d6a696361605e5d5a5754514e 60 (P 0x6c) D),(B 0x755d5b5a5251 57 (P 0x6f6d61605e) (P 0x7e7c76706f6d6c6a69675e)),(P 0x7e73706d6a61605d5a5754514e)],[(B 0x7064b1967e7c7675575552514c 60 (P 0x948e887f7b60) D),(P 0x7873706f6d6c6a67645b5a58575451)],[(B 0x7666615e5b55514f 60 (P 0x6d6964634e) D),(P 0x6d6966)],[(B 0x766d5e55514f 57 (B 0x736f645b 66 (B 0x69 72 D (B 0 81 D (K 0))) (P 0x54)) (B 0x6aa58d7c7b6460 72 (B 0x6c 66 D (B 0 81 (P 0x5a) (X 0 LeafCert.inExtraK0))) (P 0x6f6c))),(P 0x726d6964635e5d),(P 0x736f6d6a64615e5d5b),(P 0x736f6d6a64615e5d5b)],[(B 0x7666605d5a52 60 D D),(P 0x726f6c666361605d5a585752),(P 0x7b6f61605d),(P 0x666460),(P 0x6d6a6764615e)]]

theorem checkHp0_p14_51 : checkHp0Cert (14) 0x241000201041208000040208001 51 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [57,60,66,72,81,96,102,105] hp0Cert_p14_51 = true := by rfl

def hp0Cert_p14_57 : List (List CertTree) :=
[[],[(P 0x706f5d)],[(B 0x94918e887f7e7b7673706764615855524f 66 (P 0x5a575451) (K 0x635d575451))],[(P 0x8e887f7e7b7573706d6a645e5b)],[(P 0x7675726f6c6966615a585754)],[(P 0x706c6a6764),(B 0x726d64605d5b575554 81 (P 0x6a) (B 0x977c6a 72 D (K 0))),(B 0x7e7369 81 (P 0x6a) (X 0 LeafCert.inExtraK0)),(P 0x7c75696361605d)],[(P 0x78726f69676663605d58),(B 0x7e7b 60 (P 0x976f6764) D),(P 0x7b726f6c676663605d5a58)]]

theorem checkHp0_p14_57 : checkHp0Cert (14) 0x241000201041208000040208001 57 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [60,66,72,81,96,102,105] hp0Cert_p14_57 = true := by rfl

def hp0Cert_p14_60 : List (List CertTree) :=
[[],[],[(P 0x786d96907f7c7b76756963605a57),(P 0x7c75736f6d6c6a696766615e5b5a)],[(B 0x7c7b766d6c67605e5a5554 72 (P 0x58) (P 0x6664)),(P 0x7c978b7f7672706c6766605a),(P 0x6f6d6c6a69676661605e)],[(B 0x7c76736d6a6764605b5855 72 (P 0x6c5a) (P 0x726c)),(B 0xa69a766c67 66 (P 0x605e) (P 0x7e7c7270)),(B 0x7c76736d6a6764605b5855 72 (B 0x6c 81 D (X 0 LeafCert.inExtraK0)) (P 0x6c5a))],[(P 0x6a6766)]]

theorem checkHp0_p14_60 : checkHp0Cert (14) 0x241000201041208000040208001 60 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [66,72,81,96,102,105] hp0Cert_p14_60 = true := by rfl

def hp0Cert_p14_66 : List (List CertTree) :=
[[(P 0x72706d6a6664605e5d5b),(P 0x726d),(P 0x72706d6a66645e5d5b)]]

theorem checkHp0_p14_66 : checkHp0Cert (14) 0x241000201041208000040208001 66 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [72,81,96,102,105] hp0Cert_p14_66 = true := by rfl

def hp0Cert_p14_72 : List (List CertTree) :=
[[(P 0x7c78736a6664),(B 0x7372706a696664 81 D (K 0))],[(P 0x7e7b736f6c67646160)]]

theorem checkHp0_p14_72 : checkHp0Cert (14) 0x241000201041208000040208001 72 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [81,96,102,105] hp0Cert_p14_72 = true := by rfl

def hp0Cert_p14_81 : List (List CertTree) :=
[[(P 0x726d6a)]]

theorem checkHp0_p14_81 : checkHp0Cert (14) 0x241000201041208000040208001 81 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [96,102,105] hp0Cert_p14_81 = true := by rfl

def hp0Cert_p14_96 : List (List CertTree) :=
[[]]

theorem checkHp0_p14_96 : checkHp0Cert (14) 0x241000201041208000040208001 96 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [102,105] hp0Cert_p14_96 = true := by rfl

def hp0Cert_p14_102 : List (List CertTree) :=
[]

theorem checkHp0_p14_102 : checkHp0Cert (14) 0x241000201041208000040208001 102 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [105] hp0Cert_p14_102 = true := by rfl

def hp0Cert_p14_105 : List (List CertTree) :=
[]

theorem checkHp0_p14_105 : checkHp0Cert (14) 0x241000201041208000040208001 105 (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) [] hp0Cert_p14_105 = true := by rfl

def treeCert_p14 : List (List (List CertTree)) := [hp0Cert_p14_0,hp0Cert_p14_15,hp0Cert_p14_21,hp0Cert_p14_30,hp0Cert_p14_51,hp0Cert_p14_57,hp0Cert_p14_60,hp0Cert_p14_66,hp0Cert_p14_72,hp0Cert_p14_81,hp0Cert_p14_96,hp0Cert_p14_102,hp0Cert_p14_105]

theorem checkTree_p14 : checkForSCert (14) (inExtraK0 (14)) (inExtra (14)) (inLoss (14)) treeCert_p14 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(14 : Int))) = 0x241000201041208000040208001 := by rfl
  have hA : (Nat.land 0x241000201041208000040208001 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x241000201041208000040208001 = [0,15,21,30,51,57,60,66,72,81,96,102,105] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p14
  refine checkForSCertLoop_cons checkHp0_p14_0 ?_
  refine checkForSCertLoop_cons checkHp0_p14_15 ?_
  refine checkForSCertLoop_cons checkHp0_p14_21 ?_
  refine checkForSCertLoop_cons checkHp0_p14_30 ?_
  refine checkForSCertLoop_cons checkHp0_p14_51 ?_
  refine checkForSCertLoop_cons checkHp0_p14_57 ?_
  refine checkForSCertLoop_cons checkHp0_p14_60 ?_
  refine checkForSCertLoop_cons checkHp0_p14_66 ?_
  refine checkForSCertLoop_cons checkHp0_p14_72 ?_
  refine checkForSCertLoop_cons checkHp0_p14_81 ?_
  refine checkForSCertLoop_cons checkHp0_p14_96 ?_
  refine checkForSCertLoop_cons checkHp0_p14_102 ?_
  refine checkForSCertLoop_cons checkHp0_p14_105 ?_
  rfl

def hp1Cert_p15_2_15 : List CertTree :=
[]

theorem checkHp1_p15_2_15 : checkKAll (15) (32) 2 15 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 15)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (peelOutside (32) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_15 = true := by rfl

def hp1Cert_p15_2_24 : List CertTree :=
[]

theorem checkHp1_p15_2_24 : checkKAll (15) (41) 2 24 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_24 = true := by rfl

def hp1Cert_p15_2_29 : List CertTree :=
[(P 0x7a76716f)]

theorem checkHp1_p15_2_29 : checkKAll (15) (46) 2 29 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 29)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (peelOutside (46) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_29 = true := by rfl

def hp1Cert_p15_2_32 : List CertTree :=
[(P 0x8e7c6e6d6c)]

theorem checkHp1_p15_2_32 : checkKAll (15) (49) 2 32 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 32)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (peelOutside (49) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_32 = true := by rfl

def hp1Cert_p15_2_35 : List CertTree :=
[(P 0x736d6c6b6a),(P 0x6763)]

theorem checkHp1_p15_2_35 : checkKAll (15) (52) 2 35 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 35)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (peelOutside (52) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_35 = true := by rfl

def hp1Cert_p15_2_39 : List CertTree :=
[(B 0x8e7e6d6c67 15 (P 0x64) D),(P 0x7e776e6d6c),(B 0x746d6c5d 14 (P 0x63) (P 0x80))]

theorem checkHp1_p15_2_39 : checkKAll (15) (56) 2 39 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 39)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_39 = true := by rfl

def hp1Cert_p15_2_42 : List CertTree :=
[(B 0x7b756c6463 14 D (B 0x7370 15 (P 0x77) (B 0 24 (P 0x66) (B 0 29 (P 0x61) (P 0x6a))))),(P 0x726c69676463),(P 0x75968d7b6c6963)]

theorem checkHp1_p15_2_42 : checkKAll (15) (59) 2 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 42)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_42 = true := by rfl

def hp1Cert_p15_2_44 : List CertTree :=
[]

theorem checkHp1_p15_2_44 : checkKAll (15) (61) 2 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 44)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_44 = true := by rfl

def hp1Cert_p15_2_50 : List CertTree :=
[]

theorem checkHp1_p15_2_50 : checkKAll (15) (67) 2 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (67) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_50 = true := by rfl

def hp1Cert_p15_2_51 : List CertTree :=
[(P 0x756c6966),(P 0x69),(P 0x6b686663),(P 0x69),(P 0x69),(P 0x777269),(P 0x74736b66),(P 0x69),(P 0x6d6c6966),(B 0x7f6b666362 15 (P 0x61) (B 0x74 42 (B 0x69 11 (B 0 14 D (B 0 24 (P 0x6a) (B 0 32 D (B 0 35 (B 0 39 D (K 0)) (P 0x64))))) (P 0x5d)) (P 0x7e69))),(P 0x65)]

theorem checkHp1_p15_2_51 : checkKAll (15) (68) 2 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 51)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_51 = true := by rfl

def hp1Cert_p15_2_57 : List CertTree :=
[]

theorem checkHp1_p15_2_57 : checkKAll (15) (74) 2 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 57)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_57 = true := by rfl

def hp1Cert_p15_2_59 : List CertTree :=
[(B 0x655c585351 24 (P 0x5957) (B 0x716d 14 D (B 0x7470 35 (P 0x5b) (B 0x7364 32 D (B 0x67 29 (P 0x61) (P 0x5e)))))),(P 0x6a),(P 0x6b69635c5a58),(P 0x555351),(P 0x7769666563605c5b585453)]

theorem checkHp1_p15_2_59 : checkKAll (15) (76) 2 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 59)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_59 = true := by rfl

def hp1Cert_p15_2_65 : List CertTree :=
[(B 0x5f5655514f4d48 15 (P 0x4a) (B 0x6b 42 (P 0x655d) (B 0x5d 24 (P 0x53) D))),(P 0x9a71a6735f57565452),(P 0x65645f5a5655),(B 0x5f5655 24 (P 0x5953) (B 0x6ba96e6d6a 42 (P 0x54) D)),(P 0x716a69665f5b56555452),(B 0x5f5655524d48 39 (P 0x706d6257) (B 0x716d57 15 (P 0x654a) (B 0 24 (P 0x6e53) (B 0 42 (P 0x6f655a) D))))]

theorem checkHp1_p15_2_65 : checkKAll (15) (82) 2 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 65)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_65 = true := by rfl

def hp1Cert_p15_2_66 : List CertTree :=
[(P 0x635c5b575451),(P 0x6e6d5e5b),(B 0x7b5e5b 24 (P 0x67) (P 0x6a)),(P 0x7f7e7b6d5e5b),(B 0x665c5b5754514c 35 (P 0x716561) (P 0x779078)),(B 0x69665f5756555452514d45 39 (P 0x68) (P 0x7e))]

theorem checkHp1_p15_2_66 : checkKAll (15) (83) 2 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 66)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_66 = true := by rfl

def hp1Cert_p15_2_71 : List CertTree :=
[(B 0x5958575251504f 51 (P 0x78756654) (B 0x54 14 D (B 0 50 D (B 0x55 32 (P 0x61) (B 0x67 15 (P 0x5c4d) (B 0 24 (P 0x656156) (B 0 42 (P 0x6c615d) D))))))),(B 0x59575554504f4c 15 (P 0x4a) (B 0x6b 32 (P 0x5b) (B 0x5b 50 D (P 0x7652)))),(P 0x736a59),(P 0x7f6a59),(B 0x59575554 44 (P 0x615b58) (P 0x977f7370)),(B 0x786b6966635954 24 (P 0x56) (P 0x71)),(B 0x7059575554504f4c 50 D (P 0x736d52)),(B 0x5957 14 D (B 0 59 D (B 0x5b 11 (B 0x6458 15 (P 0x5c) (B 0 24 (P 0x65) (B 0 42 (P 0x6c) D))) (P 0x6158)))),(B 0x69686659575451504c4745 14 (P 0x4e) (P 0x7d55))]

theorem checkHp1_p15_2_71 : checkKAll (15) (88) 2 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 71)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_71 = true := by rfl

def hp1Cert_p15_2_72 : List CertTree :=
[(P 0x6361605e5d5a),(B 0x605d 50 (P 0x7873) (B 0x9d73 15 (P 0x6b) (B 0 59 (P 0x77) (P 0x5e)))),(P 0x6e635f5b),(B 0x6966 65 (P 0x5f5b58) (B 0x58 15 (B 0x6b 59 (P 0x71) (P 0x5e)) (P 0x64)))]

theorem checkHp1_p15_2_72 : checkKAll (15) (89) 2 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 72)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_72 = true := by rfl

def hp1Cert_p15_2_77 : List CertTree :=
[(B 0x5352514a4948 66 (P 0x5a45) (B 0x57 14 (P 0x5e) (B 0x4f 15 (P 0x5c47) (B 0 24 (P 0x5e50) (B 0 42 (B 0x7b775d 44 (P 0x6f5e4c) (B 0x807e 51 (B 0x66 29 (P 0x5e) (B 0 32 (P 0x58) (B 0 35 (P 0x5b) (B 0 39 D (B 0 50 (P 0x55) (B 0 59 (B 0 65 D (X 0 LeafCert.inExtraK0)) (P 0x4c))))))) (P 0x54))) D))))),(P 0x5e),(P 0x6b69635e),(B 0xa3706d5753514f 24 (P 0x50) (B 0x74 42 (P 0x5d) D)),(P 0x625a5857),(B 0x534a484241 66 (P 0x625e5a57545145) (B 0x5751 11 (P 0x5243) (B 0x49 42 (P 0x6c625e5d) (B 0x62 65 D (B 0x52 14 D (B 0x46 32 (P 0x67b2765e) (B 0xb2675e58 59 D (P 0x7f6d)))))))),(P 0x6257)]

theorem checkHp1_p15_2_77 : checkKAll (15) (94) 2 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 77)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_77 = true := by rfl

def hp1Cert_p15_2_80 : List CertTree :=
[(B 0x5148474642403e3d39 15 (P 0x3b) (B 0x5c50 42 (P 0x56) (B 0x5d 24 (P 0x44) D))),(B 0x62544f4e484743 15 (P 0x5c5756555041) (B 0x50 42 (P 0x998f7e7b6f6b5c) (B 0x5c 24 (P 0x5f5b59554a) D))),(P 0x63625b57565554),(B 0x6250 42 (P 0x5a575654) D),(B 0x765f5150 11 (P 0x5e5c55) (P 0x9a9473)),(B 0x7f78706a5f5b555150 42 (P 0x54) D),(P 0x5655),(P 0x5b),(P 0x6a64615f5b51504f),(P 0x62605b54),(B 0x6250484746 42 (P 0x5b5a575654) (B 0x6d5c54 24 (P 0x594a44) D)),(B 0xb566625b57545150474643 42 (P 0x5c5a) (P 0x715c)),(B 0x625048474642403e3d39 15 (P 0x3b) (B 0x5c 42 (P 0x5d) (B 0x68 24 (P 0x44) D))),(P 0x62605c5854),(B 0x625348473a39 15 (P 0x5650) (B 0x5c 39 (P 0x6e68) (B 0 42 (P 0x6f6b) (B 0 24 (B 0x716e655f59 50 D (P 0x7d)) D))))]

theorem checkHp1_p15_2_80 : checkKAll (15) (97) 2 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 80)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_80 = true := by rfl

def hp1Cert_p15_2_81 : List CertTree :=
[(B 0x5a57514f4b48 35 (P 0x756c605d5452) (B 0x69 15 (P 0x55) (B 0 29 (P 0x6c6a6354) (B 0 57 (P 0x5554) (B 0x6c 14 (P 0x63605d49) (P 0x8e75605d54)))))),(B 0xb6574f4e 11 (P 0x5d5b5a5251) (B 0x635a51 42 (P 0x7b716f60) (B 0x6f 15 (P 0x554a) (B 0 35 (P 0x6b69) (B 0x69 57 (P 0x7f6c60) (P 0x7660)))))),(B 0x6b685e5c5755544d4a484542 57 D (B 0x5a 11 D (B 0 24 D (B 0 29 (P 0x5d) (B 0 35 (B 0 39 D (B 0 42 (P 0x69) (B 0 44 (P 0x67) (B 0 51 (P 0x6d) (B 0 32 (P 0x60) (B 0 59 (P 0x58) (B 0 65 (P 0x52) (X 0 LeafCert.inExtraK0)))))))) (P 0x63)))))),(P 0x6e5f57534f),(P 0x5a),(P 0x6f6057),(P 0x6157),(P 0x5d),(P 0x5d),(B 0x786057 35 (P 0x9d75726d6b) (P 0x6154)),(B 0xa37b605a57554f 24 (P 0x7d6f6c) D),(B 0xa3777457534f 42 (P 0x5b5a) D),(B 0xb25f5756524d4845 42 (P 0x5b5a4b) (P 0x6f6ea7716b5b)),(B 0x59575048474542 15 (P 0x4a40) (B 0x684f4c40 14 (P 0x3f) (B 0x55 42 (B 0x987b6f655a 11 D (P 0x7e)) (P 0x756b65)))),(B 0x5a57514b48 14 (P 0x6361b2ad6c605d49) (P 0xb26c6361605d5449)),(P 0x5a4a4948),(B 0x5748474543423e36 77 (P 0x5a4c4b4637) (B 0 24 (B 0x584f4bb76e625f5953 15 (P 0x56) (P 0x6b)) (B 0x5f 29 (P 0x6b625d5b4e) (B 0 57 (P 0xb58077605c5a504f4b) (B 0 39 (P 0x6fb8a76e6259) (B 0x62 15 (P 0x71685c5a56504941) (B 0x50 42 (B 0x776b685c5a 59 (P 0x807b716c) (B 0x7b71 11 D (B 0 71 D (B 0x4c3d 14 (P 0x4e3f) (B 0 32 D (B 0 35 (P 0x63) (B 0 44 (P 0x6c5d) (B 0 50 D (B 0 51 D (B 0 72 D (X 0 LeafCert.inExtraK0))))))))))) D)))))))]

theorem checkHp1_p15_2_81 : checkKAll (15) (98) 2 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 81)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 81)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_81 = true := by rfl

def t_p15_2_92_0 : CertTree := (B 0x4443423b3a39 81 (P 0x584b4536) (B 0x48 72 (P 0x5854535251504f4e3f) (B 0x51 66 (P 0xb569665a575445) (B 0x57 15 (P 0x584d4738) (B 0 24 (P 0x585653525041) (B 0 42 (B 0x7b776c53 51 (B 0x9c7a78716966 14 D (B 0 29 (P 0x4f) (B 0 32 (P 0x49) (B 0 39 D (B 0 50 (P 0x46) (B 0 59 (P 0x6d5b) (B 0 65 (B 0 71 D (B 0 35 (B 0x4c 44 (K 0) (P 0x55)) (B 0x4c 44 (P 0x55) (K 0)))) (P 0x46)))))))) (P 0x6854)) D))))))
theorem ct_p15_2_92_0 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 11 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_92_0 = true := by rfl
def t_p15_2_92_1 : CertTree := (B 0x504f4c 15 (P 0x4d4a) (B 0 32 D (B 0 71 (P 0x5e555352) (B 0x55 65 (P 0x736e5d5b58) (B 0xadab645b 24 (P 0x53) (B 0 42 (P 0x65) D))))))
theorem ct_p15_2_92_1 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_92_1 = true := by rfl
def t_p15_2_92_2 : CertTree := (B 0x565351 44 (B 0x7e 14 D (B 0 32 D (B 0 35 (P 0x5b) (B 0 42 (P 0x62) (B 0 50 (B 0 51 D (B 0 57 (P 0x5d) (B 0 66 (K 0) (P 0x54)))) (P 0x64)))))) (P 0xad7e))
theorem ct_p15_2_92_2 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_92_2 = true := by rfl
def t_p15_2_92_3 : CertTree := (B 0x6d675857514f 42 (P 0x5d53) D)
theorem ct_p15_2_92_3 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_92_3 = true := by rfl
def t_p15_2_92_4 : CertTree := (P 0x9d8e7f5e57514f)
theorem ct_p15_2_92_4 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_92_4 = true := by rfl
def t_p15_2_92_5 : CertTree := (P 0x5751)
theorem ct_p15_2_92_5 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_92_5 = true := by rfl
def t_p15_2_92_6 : CertTree := (P 0x5d)
theorem ct_p15_2_92_6 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_92_6 = true := by rfl
def t_p15_2_92_7 : CertTree := (P 0x6d5e57514f)
theorem ct_p15_2_92_7 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 59 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_92_7 = true := by rfl
def t_p15_2_92_8 : CertTree := (B 0x575251484442 42 (P 0x625d53) (B 0x53 24 (P 0x5041) D))
theorem ct_p15_2_92_8 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_92_8 = true := by rfl
def t_p15_2_92_9 : CertTree := (B 0x54 14 (P 0xab6c605d) (B 0x635d 24 (B 0x53 29 (P 0x6c) (B 0 32 D (B 0 35 D (B 0 42 D (B 0 44 (B 0 50 (B 0 51 (P 0x66) (B 0 66 (P 0x57) (B 0 71 (P 0x52) (K 0)))) (P 0x67)) (P 0x7b)))))) (P 0x5653)))
theorem ct_p15_2_92_9 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_92_9 = true := by rfl
def t_p15_2_92_10 : CertTree := (B 0x504f4c 72 (P 0x7e63605d5451) (B 0x5451 71 (P 0x585552) (B 0x55 15 (P 0x4d4a) (B 0 24 (P 0x5653) (B 0 42 (P 0x6f68) D)))))
theorem ct_p15_2_92_10 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_92_10 = true := by rfl
def t_p15_2_92_11 : CertTree := (B 0x5a504f4c4b 35 (B 0x7569 15 (P 0x4a) (B 0x56 24 (B 0 29 (P 0x54) (B 0 32 D (B 0 42 (P 0x65) (B 0 44 (P 0x6d) (B 0 51 D (B 0 65 D (B 0 71 (P 0x52) (B 0 72 (P 0x51) (B 0 80 (P 0x5f) (B 0 14 (P 0x55) (B 0x49 57 (P 0x60) (B 0 59 (K 0) (P 0x5e))))))))))))) (P 0x53))) (P 0x7569))
theorem ct_p15_2_92_11 : checkOneKTree (15) (109) 2 92 0x100321860a0c14892102c804 0x100000000000000000000004 0x80c325860a4c908964204000 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_92_11 = true := by rfl
def hp1Cert_p15_2_92 : List CertTree := [t_p15_2_92_0,t_p15_2_92_1,t_p15_2_92_2,t_p15_2_92_3,t_p15_2_92_4,t_p15_2_92_5,t_p15_2_92_6,t_p15_2_92_7,t_p15_2_92_8,t_p15_2_92_9,t_p15_2_92_10,t_p15_2_92_11]

theorem checkHp1_p15_2_92 : checkKAll (15) (109) 2 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 92)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_92 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 92)) = 0x100321860a0c14892102c804 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) = 0x100000000000000000000004 := by rfl
  have hRem : (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (15))))) = 0x80c325860a4c908964204000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_2_92
  refine checkKAll_of_dirs (cs1 := [t_p15_2_92_7,t_p15_2_92_8,t_p15_2_92_9,t_p15_2_92_10,t_p15_2_92_11]) (aBits := [11,14,15,17,24,29,32,35,39,42,44]) (bBits := [50,51,57,59,65,66,71,72,77,80,81]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_2_92_0 ?_; refine checkKDirList_cons_tree ct_p15_2_92_1 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_2_92_2 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_2_92_3 ?_; refine checkKDirList_cons_tree ct_p15_2_92_4 ?_; refine checkKDirList_cons_tree ct_p15_2_92_5 ?_; refine checkKDirList_cons_tree ct_p15_2_92_6 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_2_92_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_2_92_8 ?_; refine checkKDirList_cons_tree ct_p15_2_92_9 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_2_92_10 ?_; refine checkKDirList_cons_tree ct_p15_2_92_11 ?_; rfl

def t_p15_2_95_0 : CertTree := (B 0x4241393834332f2e2a 15 (P 0x4a48472c) (B 0x5c4d 24 (P 0xb05f59535035) (B 0x53 42 (P 0x9f7b7771655047) D)))
theorem ct_p15_2_95_0 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 11 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_95_0 = true := by rfl
def t_p15_2_95_1 : CertTree := (B 0x4e43 81 (P 0x5c5a5754534f4d4b4842) (B 0x48 15 (P 0xab685d5c5857504d4741) (B 0x4d41 35 (P 0xa6705554534f49) (B 0 39 (P 0x625f5953) (B 0 42 (P 0x9c80776f5c) (B 0 24 (B 0xb85f53504a 77 (P 0x544f4c) (B 0x4f4c 72 (B 0x51 44 D (P 0x7e)) (P 0x5451))) D))))))
theorem ct_p15_2_95_1 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_95_1 = true := by rfl
def t_p15_2_95_2 : CertTree := (B 0x56504d49484743 24 D (B 0x624a 42 (P 0x776b5c) (B 0x5c 71 D (B 0x4c 35 (P 0x55) (P 0x7d)))))
theorem ct_p15_2_95_2 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_95_2 = true := by rfl
def t_p15_2_95_3 : CertTree := (B 0x5f53 72 (B 0x51 44 (P 0x64) (P 0x7e)) (P 0x5451))
theorem ct_p15_2_95_3 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_95_3 = true := by rfl
def t_p15_2_95_4 : CertTree := (B 0x534d49484241 42 (P 0x5c5047) D)
theorem ct_p15_2_95_4 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_95_4 = true := by rfl
def t_p15_2_95_5 : CertTree := (B 0x514d48464241 42 (P 0x47) D)
theorem ct_p15_2_95_5 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_95_5 = true := by rfl
def t_p15_2_95_6 : CertTree := (B 0x55514f4d48464241 42 (P 0x47) D)
theorem ct_p15_2_95_6 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_95_6 = true := by rfl
def t_p15_2_95_7 : CertTree := (B 0x70514d494846 42 (P 0x47) D)
theorem ct_p15_2_95_7 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 59 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_7 = true := by rfl
def t_p15_2_95_8 : CertTree := (B 0x7f73514f4d4c48464241 42 (P 0x47) D)
theorem ct_p15_2_95_8 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_8 = true := by rfl
def t_p15_2_95_9 : CertTree := (P 0x53)
theorem ct_p15_2_95_9 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_9 = true := by rfl
def t_p15_2_95_10 : CertTree := (B 0x514d484642413938 42 (P 0x47) D)
theorem ct_p15_2_95_10 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_10 = true := by rfl
def t_p15_2_95_11 : CertTree := (P 0x53)
theorem ct_p15_2_95_11 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_11 = true := by rfl
def t_p15_2_95_12 : CertTree := (B 0x54534d4948 29 (P 0x554f) (B 0x4f 35 (P 0x55) (B 0x5b 32 (P 0x7c76) (B 0x7c 44 D (P 0x7f)))))
theorem ct_p15_2_95_12 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_12 = true := by rfl
def t_p15_2_95_13 : CertTree := (B 0x574d494843 72 (P 0x53514f4b) (B 0x54514b 24 (P 0x504f4a) (P 0xa57e50)))
theorem ct_p15_2_95_13 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_13 = true := by rfl
def t_p15_2_95_14 : CertTree := (B 0x443938 15 (P 0x5651504f4d4a48474241) (B 0x4d 81 (P 0x5c574b484542) (B 0x4842 39 (P 0x6e625f5953) (B 0 42 (P 0xa39c776b625c) (B 0 24 (B 0xc1b2655f5956504a 72 (B 0x51 44 (P 0x7e) (P 0x7b)) (P 0x5451)) D)))))
theorem ct_p15_2_95_14 : checkOneKTree (15) (112) 2 95 0x900321860a0c14892102c804 0x800000000000000000000004 0xa0110c325860a4c908964204820 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_95_14 = true := by rfl
def hp1Cert_p15_2_95 : List CertTree := [t_p15_2_95_0,t_p15_2_95_1,t_p15_2_95_2,t_p15_2_95_3,t_p15_2_95_4,t_p15_2_95_5,t_p15_2_95_6,t_p15_2_95_7,t_p15_2_95_8,t_p15_2_95_9,t_p15_2_95_10,t_p15_2_95_11,t_p15_2_95_12,t_p15_2_95_13,t_p15_2_95_14]

theorem checkHp1_p15_2_95 : checkKAll (15) (112) 2 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 95)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_95 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 95)) = 0x900321860a0c14892102c804 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) = 0x800000000000000000000004 := by rfl
  have hRem : (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (15))))) = 0xa0110c325860a4c908964204820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_2_95
  refine checkKAll_of_dirs (cs1 := [t_p15_2_95_7,t_p15_2_95_8,t_p15_2_95_9,t_p15_2_95_10,t_p15_2_95_11,t_p15_2_95_12,t_p15_2_95_13,t_p15_2_95_14]) (aBits := [11,14,15,17,24,29,32,35,39,42,44]) (bBits := [50,51,57,59,65,66,71,72,77,80,81,92]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_2_95_0 ?_; refine checkKDirList_cons_tree ct_p15_2_95_1 ?_; refine checkKDirList_cons_tree ct_p15_2_95_2 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_2_95_3 ?_; refine checkKDirList_cons_tree ct_p15_2_95_4 ?_; refine checkKDirList_cons_tree ct_p15_2_95_5 ?_; refine checkKDirList_cons_tree ct_p15_2_95_6 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_2_95_7 ?_; refine checkKDirList_cons_tree ct_p15_2_95_8 ?_; refine checkKDirList_cons_tree ct_p15_2_95_9 ?_; refine checkKDirList_cons_tree ct_p15_2_95_10 ?_; refine checkKDirList_cons_tree ct_p15_2_95_11 ?_; refine checkKDirList_cons_tree ct_p15_2_95_12 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_2_95_13 ?_; refine checkKDirList_cons_tree ct_p15_2_95_14 ?_; rfl

def t_p15_2_102_0 : CertTree := (B 0x4339343130 15 (P 0x47453b382e) (B 0x2e 14 (P 0x514e4c4b49484645) (B 0 81 (P 0x4f4e4c4b49484645) (B 0x36 32 (B 0x57483d33 71 (B 0x59 29 (B 0 72 D (P 0x3f)) (P 0x3c)) (P 0xb0ada7a4a066)) (B 0x48 72 (B 0x4e3f33 29 (P 0x514c494645) (B 0 77 (P 0x6c532b) (B 0x6c3a 44 D (B 0 35 (P 0x4b42) (B 0x42 59 (P 0x774c) (B 0x4c 50 (P 0x5a) (P 0x51))))))) (B 0x3f 50 (B 0x695142 92 (P 0x442b) (B 0x7d6e3d 29 (B 0x554b3c 59 (P 0x775e) (P 0x5a)) (P 0x553c))) (B 0x51 92 (B 0x443a2b 39 (P 0x5950) (B 0x50 66 (B 0xce7d57 57 (P 0x6252) (P 0x6b)) (P 0x7d))) (B 0x3d2b 59 (B 0x9e7b5a 77 (B 0x6c574c 29 (P 0x55) (P 0x3c)) (P 0x3a)) (B 0x5a 77 (P 0x534c3a) (B 0x3a 39 (P 0x746e4f) (B 0x4f 65 (P 0x6b6746) (B 0x46 57 (B 0xce777260 29 (P 0x7c765d) (P 0x3c)) (B 0 29 (P 0x4e3c) (B 0xce3c 66 (P 0x5745) (B 0x45 35 (P 0x766463) (B 0x6442 24 (P 0x8056) (B 0 44 (P 0x4b) (B 0 80 (P 0x37) (P 0x6a)))))))))))))))))))
theorem ct_p15_2_102_0 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 11 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_0 = true := by rfl
def t_p15_2_102_1 : CertTree := (B 0x4e46454342 15 (P 0x5c554d4740) (B 0x40 77 (P 0x65b2534c) (B 0x4c 32 (P 0x57554948) (B 0 39 (P 0x7e6e4f) (B 0 42 (P 0x776f62) (B 0 44 (P 0x57554948) (B 0 50 (P 0xa68b7d6e) (B 0 51 (P 0x664f) (B 0 65 (P 0x58554f) (B 0 66 (P 0x6f574f) (B 0 71 (P 0x5b595552) (B 0 72 (P 0x57554948) (B 0 57 (B 0x6057 35 (P 0x75) (B 0 81 (P 0x695448) (B 0x5448 59 (P 0x7f) (P 0x5e)))) (B 0x6f6760 24 (P 0x745f) (B 0 59 (P 0x6c) (P 0x5e))))))))))))))))
theorem ct_p15_2_102_1 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_1 = true := by rfl
def t_p15_2_102_2 : CertTree := (P 0x4d47464543423b39343330)
theorem ct_p15_2_102_2 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_2 = true := by rfl
def t_p15_2_102_3 : CertTree := (B 0x5f4f 35 (P 0x7563) (P 0x54))
theorem ct_p15_2_102_3 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_3 = true := by rfl
def t_p15_2_102_4 : CertTree := (P 0x4f)
theorem ct_p15_2_102_4 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_4 = true := by rfl
def t_p15_2_102_5 : CertTree := (B 0x574f4843 59 (P 0x5a4c) (B 0x4c 42 (P 0x7b76625d) (B 0x5d49 51 (P 0x5245) (P 0x7c))))
theorem ct_p15_2_102_5 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_5 = true := by rfl
def t_p15_2_102_6 : CertTree := (B 0x7d634f4843 32 D (B 0x51 51 (P 0x52) (P 0x64)))
theorem ct_p15_2_102_6 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_6 = true := by rfl
def t_p15_2_102_7 : CertTree := (P 0x574f48)
theorem ct_p15_2_102_7 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_7 = true := by rfl
def t_p15_2_102_8 : CertTree := (B 0x624e 24 (P 0x5f) (P 0xa4716f6a))
theorem ct_p15_2_102_8 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_2_102_8 = true := by rfl
private abbrev v_p15_2_102_9 := verifyTree (15) (119) 2 102 45 true (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) 
def t_p15_2_102_9 : CertTree := (P 0x4f)
theorem ct_p15_2_102_9 : v_p15_2_102_9 26 0x40000000000200000000000004 0x4000010002020c008001000004 0x200008100020840008100004000 0x200008100020840008100004000 [(0x200000000000000000000004000,0x800000000000000),(0x20040000000000000,0),(0x100000000008000000000,0),(0x8000000000000100000000,0)] t_p15_2_102_9 = true := by rfl
theorem ct_p15_2_102_9_k : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 57 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_9 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000200000000000004) (Pc2 := 0x4000010002020c008001000004) (r2 := 0x20190c32486084c908964204000) (m2 := 0) (c2 := []) (r3 := 0x200008100020840008100004000) (m3 := 0x200008100020840008100004000) (c3 := [(0x200000000000000000000004000,0x800000000000000),(0x20040000000000000,0),(0x100000000008000000000,0),(0x8000000000000100000000,0)]) rfl rfl rfl ct_p15_2_102_9
private abbrev v_p15_2_102_10 := verifyTree (15) (119) 2 102 43 true (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) 
def t_p15_2_102_10 : CertTree := (P 0x5a)
theorem ct_p15_2_102_10 : v_p15_2_102_10 26 0x40000000000800000000000004 0x40000101020a0c008101000004 0x200008101020240808100004000 0x200008101020240808100004000 [(0x200000000000000000000004000,0x200000000000000),(0x20040000000000000,0),(0x1000000800000000000,0),(0x100000000008000000000,0),(0x8000000000000100000000,0)] t_p15_2_102_10 = true := by rfl
theorem ct_p15_2_102_10_k : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 59 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_10 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000800000000000004) (Pc2 := 0x40000101020a0c008101000004) (r2 := 0x20190c32186024c908964204000) (m2 := 0) (c2 := []) (r3 := 0x200008101020240808100004000) (m3 := 0x200008101020240808100004000) (c3 := [(0x200000000000000000000004000,0x200000000000000),(0x20040000000000000,0),(0x1000000800000000000,0),(0x100000000008000000000,0),(0x8000000000000100000000,0)]) rfl rfl rfl ct_p15_2_102_10
def t_p15_2_102_11 : CertTree := (P 0x574f48)
theorem ct_p15_2_102_11 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_11 = true := by rfl
def t_p15_2_102_12 : CertTree := (P 0x6157544f)
theorem ct_p15_2_102_12 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_12 = true := by rfl
def t_p15_2_102_13 : CertTree := (B 0x594f48 66 (P 0x696657545245) (P 0x9b786b5745))
theorem ct_p15_2_102_13 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_13 = true := by rfl
def t_p15_2_102_14 : CertTree := (B 0x574e4843 42 (P 0x7b625d) (B 0x5d49 44 D (P 0x7b)))
theorem ct_p15_2_102_14 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_14 = true := by rfl
def t_p15_2_102_15 : CertTree := (B 0x534f4843 66 (P 0x695745) (B 0x5745 71 (P 0x9b7840) (B 0x6540 59 (P 0x5a4c) (P 0x95746d5e4c))))
theorem ct_p15_2_102_15 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_15 = true := by rfl
def t_p15_2_102_16 : CertTree := (B 0x625f4f 35 (P 0x7663) (P 0x54))
theorem ct_p15_2_102_16 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_16 = true := by rfl
def t_p15_2_102_17 : CertTree := (B 0x574845433d 35 (P 0x8b7d7569614f) (B 0x42 51 (P 0x52) (B 0x69 71 (P 0x66595240) (B 0x40 59 (P 0x55544f4b) (B 0x61 72 (P 0xad78635e4e) (B 0x54 24 (P 0x7d746d655e50) (B 0 80 (P 0x4937) (B 0 77 (P 0xc7b2a29f78534c) (B 0x4f3a 50 (P 0xac7d7a786e) (B 0xac78 44 (B 0x6c 32 (P 0x3f) (P 0x67)) (P 0x4b)))))))))))
theorem ct_p15_2_102_17 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_17 = true := by rfl
def t_p15_2_102_18 : CertTree := (B 0x443d3a3934333130 15 (P 0x514f4a46454342402e) (B 0 29 (P 0x514f4e4c46454342403c2d) (B 0 51 (P 0xab665c45) (B 0 14 (B 0x4f4e4c46454342403f 32 D (B 0 39 (P 0x625f) (B 0 42 (P 0x5b) (B 0 44 D (B 0 65 (P 0x5855) (B 0 66 (P 0x57) (B 0 50 (P 0x63) (B 0 71 (P 0x52) (B 0 72 D (B 0 24 (B 0x53 80 (B 0x5549 57 (P 0x60) (B 0 59 (P 0x6c) (B 0 35 (P 0x6a) (B 0 81 (P 0x48) (K 0))))) (P 0x805549)) (B 0x5f53 57 (B 0 59 (B 0 81 (P 0x48) (B 0 35 (B 0x54 80 (X 0 LeafCert.inExtraK0) (P 0x49)) (B 0x54 80 (P 0x49) (X 0 LeafCert.inExtraK0)))) (P 0x6c)) (P 0x60)))))))))))) (B 0x4f432d 66 (P 0xb19b69574536) (B 0x45 71 (P 0x6b6866b952) (B 0x40 59 (P 0x6c55c2bfb5b15a56) (B 0 24 (B 0x55c256534c464241 80 (B 0x49 57 (P 0x80) (P 0x60)) (P 0x8049)) (B 0x56 57 (B 0x6f6c5f53504e 32 D (B 0 39 (P 0x62) (B 0 44 (P 0x5d) (B 0 50 (P 0x63) (B 0 65 (P 0x58) (B 0 81 (P 0x48) (B 0 35 (B 0x54 80 (X 0 LeafCert.inExtraK0) (P 0x49)) (B 0x54 80 (P 0x49) (X 0 LeafCert.inExtraK0))))))))) (B 0xb974 35 (P 0x867f78634c) (B 0x42 80 D (B 0x574c 81 (P 0x7a6936) (B 0x5e5436 42 (B 0x53 32 (P 0x49) (B 0 39 D (B 0 44 D (B 0 50 D (B 0 65 D (B 0 72 (X 0 LeafCert.inExtraK0) (P 0x3f))))))) (P 0x7253))))))))))))))
theorem ct_p15_2_102_18 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_18 = true := by rfl
def t_p15_2_102_19 : CertTree := (B 0x4542412f 15 (P 0x5451504f4740) (B 0x5c4d40 11 (P 0x4b3c) (B 0x4f43 29 (P 0x5451504e) (B 0 32 D (B 0 72 D (B 0x51 39 (P 0x625f) (B 0 42 (P 0xad6f) (B 0 77 (P 0x54504c) (B 0x62 24 (P 0x805f50) (B 0x50 57 (B 0x8060 35 (P 0x5b) (B 0 44 (P 0x5d) (B 0 50 (B 0 51 (P 0x64) (B 0 66 (P 0x57) (B 0 71 (P 0x52) (B 0 81 (P 0x48) (B 0 92 (B 0 14 (B 0x3f 59 (X 0 LeafCert.inExtraK0) (P 0x5e)) (B 0x3f 59 (P 0x5e) (X 0 LeafCert.inExtraK0))) (P 0x3d)))))) (P 0x67)))) (P 0x7160)))))))))))
theorem ct_p15_2_102_19 : checkOneKTree (15) (119) 2 102 0x40900321860a0c14892102c804 0x40000000000000000000000004 0x20190c325860a4c908964204000 95 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_2_102_19 = true := by rfl
def hp1Cert_p15_2_102 : List CertTree := [t_p15_2_102_0,t_p15_2_102_1,t_p15_2_102_2,t_p15_2_102_3,t_p15_2_102_4,t_p15_2_102_5,t_p15_2_102_6,t_p15_2_102_7,t_p15_2_102_8,t_p15_2_102_9,t_p15_2_102_10,t_p15_2_102_11,t_p15_2_102_12,t_p15_2_102_13,t_p15_2_102_14,t_p15_2_102_15,t_p15_2_102_16,t_p15_2_102_17,t_p15_2_102_18,t_p15_2_102_19]

theorem checkHp1_p15_2_102 : checkKAll (15) (119) 2 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 102)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_2_102 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 2 102)) = 0x40900321860a0c14892102c804 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) = 0x40000000000000000000000004 := by rfl
  have hRem : (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (15))))) = 0x20190c325860a4c908964204000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_2_102
  refine checkKAll_of_dirs (cs1 := [t_p15_2_102_9,t_p15_2_102_10,t_p15_2_102_11,t_p15_2_102_12,t_p15_2_102_13,t_p15_2_102_14,t_p15_2_102_15,t_p15_2_102_16,t_p15_2_102_17,t_p15_2_102_18,t_p15_2_102_19]) (aBits := [11,14,15,17,24,29,32,35,39,42,44,50,51]) (bBits := [57,59,65,66,71,72,77,80,81,92,95]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_2_102_0 ?_; refine checkKDirList_cons_tree ct_p15_2_102_1 ?_; refine checkKDirList_cons_tree ct_p15_2_102_2 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_2_102_3 ?_; refine checkKDirList_cons_tree ct_p15_2_102_4 ?_; refine checkKDirList_cons_tree ct_p15_2_102_5 ?_; refine checkKDirList_cons_tree ct_p15_2_102_6 ?_; refine checkKDirList_cons_tree ct_p15_2_102_7 ?_; refine checkKDirList_cons_tree ct_p15_2_102_8 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_tree ct_p15_2_102_9_k ?_; refine checkKDirList_cons_tree ct_p15_2_102_10_k ?_; refine checkKDirList_cons_tree ct_p15_2_102_11 ?_; refine checkKDirList_cons_tree ct_p15_2_102_12 ?_; refine checkKDirList_cons_tree ct_p15_2_102_13 ?_; refine checkKDirList_cons_tree ct_p15_2_102_14 ?_; refine checkKDirList_cons_tree ct_p15_2_102_15 ?_; refine checkKDirList_cons_tree ct_p15_2_102_16 ?_; refine checkKDirList_cons_tree ct_p15_2_102_17 ?_; refine checkKDirList_cons_tree ct_p15_2_102_18 ?_; refine checkKDirList_cons_tree ct_p15_2_102_19 ?_; rfl

def hp0Cert_p15_2 : List (List CertTree) := [hp1Cert_p15_2_15,hp1Cert_p15_2_24,hp1Cert_p15_2_29,hp1Cert_p15_2_32,hp1Cert_p15_2_35,hp1Cert_p15_2_39,hp1Cert_p15_2_42,hp1Cert_p15_2_44,hp1Cert_p15_2_50,hp1Cert_p15_2_51,hp1Cert_p15_2_57,hp1Cert_p15_2_59,hp1Cert_p15_2_65,hp1Cert_p15_2_66,hp1Cert_p15_2_71,hp1Cert_p15_2_72,hp1Cert_p15_2_77,hp1Cert_p15_2_80,hp1Cert_p15_2_81,hp1Cert_p15_2_92,hp1Cert_p15_2_95,hp1Cert_p15_2_102]

theorem checkHp0_p15_2 : checkHp0Cert (15) 0x40900321860a0c14892102c804 2 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [11,14,15,17,24,29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_2 = true := by
  unfold hp0Cert_p15_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_15 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_2_102 ?_
  rfl

end Gk04
