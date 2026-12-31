import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p5_42_54 : List CertTree :=
[]

theorem checkHp1_p5_42_54 : checkKAll (5) (101) 42 54 (Nat.land 0x240008201041040048041200201 (rangeMask 42 54)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_54 = true := by rfl

def hp1Cert_p5_42_60 : List CertTree :=
[(P 0x9788787675706c6a69676664615e5d5b5a58575251)]

theorem checkHp1_p5_42_60 : checkKAll (5) (107) 42 60 (Nat.land 0x240008201041040048041200201 (rangeMask 42 60)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_60 = true := by rfl

def hp1Cert_p5_42_66 : List CertTree :=
[(B 0x736d605b5a5554 54 (X 0x94887b7675706a645d58 LeafCert.inExtraK0) (P 0x7b756a64635d58))]

theorem checkHp1_p5_42_66 : checkKAll (5) (113) 42 66 (Nat.land 0x240008201041040048041200201 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_66 = true := by rfl

def hp1Cert_p5_42_72 : List CertTree :=
[(K 0x6f6a6967666463615e585754524f4e4c4542),(P 0x756f6c6a6967666463615e5d585754524f4e4c4542),(B 0x6d6c675e58 54 (B 0 60 (P 0x6f6a6964635d) (P 0x766f6a64635d)) (B 0x7b75 60 (X 0x5d (LeafCert.neitherK0 [(57,[(-22,2),(-15,-1),(-10,-2)]),(50,[(-22,-1),(-10,2)]),(32,[(-10,-1)])])) (P 0x64635d)))]

theorem checkHp1_p5_42_72 : checkKAll (5) (119) 42 72 (Nat.land 0x240008201041040048041200201 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_72 = true := by rfl

def hp1Cert_p5_42_81 : List CertTree :=
[(B 0xac7b726c676654514e4946 60 (P 0x5d5b5a58524f) (P 0x619f78736d695b5a4f)),(P 0x6c666361605e5d5b585452514f4c4b4946),(P 0x8778766f5ea88e6d6c6a67615b585554514c4b4946),(B 0x6c66514b48 60 (P 0x786a67615e5b5a5852) (B 0x9f999690755b5a4f 54 (P 0x6d6a54) (P 0x726f6a54)))]

theorem checkHp1_p5_42_81 : checkKAll (5) (128) 42 81 (Nat.land 0x240008201041040048041200201 (rangeMask 42 81)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_81 = true := by rfl

def hp1Cert_p5_42_87 : List CertTree :=
[(B 0x55524940 66 (P 0x767573706c6764615e4b48) (B 0x7b756c66615e574b48 60 (P 0x5a45) (B 0x85736f5b5445 72 D (K 0x42)))),(P 0x7b7675726f6c6a6966645d5857555452514e49),(P 0x696361605e5d5b5857554b49),(B 0x7b756c66555249 60 (P 0x858178736a67645b45) (B 0x6f645b4e45 66 (P 0x5e5754) (P 0x726763615e54))),(B 0x615e5b58554f4948 54 (B 0x7b756c6764 60 (P 0x51) (P 0x60)) (P 0x6c696463604b))]

theorem checkHp1_p5_42_87 : checkKAll (5) (134) 42 87 (Nat.land 0x240008201041040048041200201 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_87 = true := by rfl

def hp1Cert_p5_42_102 : List CertTree :=
[(B 0x46 87 (P 0x726f6c6963605d5a5755544b494842) (B 0x6c675549 81 (P 0x7b787573726d615b584f48) (B 0x5a5448 66 (B 0x524b 60 (B 0x45 72 (P 0x87817b75695d5851) (P 0x7b767569635d5851)) (B 0x694c45 72 (P 0x635e5d5851) (X 0x7b645d5851 LeafCert.inExtraK0))) (B 0x7557524b 60 (P 0x70695e45) (P 0x64635e584c45))))),(B 0x554e4946 66 (B 0x9c6d605752514b 72 (P 0x6a645e5d58) (B 0x70645e5d58 81 D (X 0 LeafCert.inExtraK0))) (P 0x705eab9f9c9a6d6964605752)),(P 0x6f696463615e5b57555452514e4c4b),(B 0x9c755a544e4c48 72 (P 0x6766615e5d5855514f49) (B 0x84787267665e5d58514f 66 D (K 0))),(B 0x605a554e 60 (P 0x6964635d5b57514c) (B 0x6f644c 66 (P 0x6a635d5752) (P 0x72a3948b6d52)))]

theorem checkHp1_p5_42_102 : checkKAll (5) (149) 42 102 (Nat.land 0x240008201041040048041200201 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_102 = true := by rfl

def hp1Cert_p5_42_105 : List CertTree :=
[(P 0x5d),(P 0x5e5a5857524c),(P 0x5452),(P 0x5e5a5857524c),(P 0x5d),(B 0x5d5a57545251 54 (B 0x6355 72 (P 0x58) (P 0x6967)) (P 0x6c63605855))]

theorem checkHp1_p5_42_105 : checkKAll (5) (152) 42 105 (Nat.land 0x240008201041040048041200201 (rangeMask 42 105)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_42_105 = true := by rfl

def hp0Cert_p5_42 : List (List CertTree) := [hp1Cert_p5_42_54,hp1Cert_p5_42_60,hp1Cert_p5_42_66,hp1Cert_p5_42_72,hp1Cert_p5_42_81,hp1Cert_p5_42_87,hp1Cert_p5_42_102,hp1Cert_p5_42_105]

theorem checkHp0_p5_42 : checkHp0Cert (5) 0x240008201041040048041200201 42 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [54,60,66,72,81,87,102,105] hp0Cert_p5_42 = true := by
  unfold hp0Cert_p5_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_42_105 ?_
  rfl

def hp0Cert_p5_54 : List (List CertTree) :=
[[],[],[(X 0x768d7b75726f6d6960575554 LeafCert.inExtraK0)],[(P 0x75706d6c6a6764615b)],[(B 0x6d4946 66 (P 0x6766615e5a574b) (B 0x705e5b5a554f4c4b 72 (P 0x67635d54514e) (P 0x726c6764636054514e))),(B 0x5e4c 60 (P 0x726f6a696764615b5a5755) D),(P 0x67665d58555251)],[(B 0x6d5e4c46 87 (P 0x7876726c69635d5a544e) (B 0x6c55 72 (B 0x75675851 66 (P 0x645752) (P 0x6964635d544b)) (P 0x7b757367645d5851))),(P 0x67645755524c),(P 0x64635e5d5a),(P 0x6d6a696361605d5b5a5855),(B 0x6c605e5d5a 72 (P 0x6658) (P 0x737267))],[(P 0x66636160),(P 0x7573706d9a6a6764615e5b5855524943)]]

theorem checkHp0_p5_54 : checkHp0Cert (5) 0x240008201041040048041200201 54 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [60,66,72,81,87,102,105] hp0Cert_p5_54 = true := by rfl

def hp0Cert_p5_60 : List (List CertTree) :=
[[],[],[(B 0x9975736d57554c 72 (P 0x64635854514e) (K 0x94787672706f6a61605b54514f)),(P 0x66645251)],[(B 0x787387817b756c67645d5b585554 66 D (P 0x5a))],[(B 0x63605e5d5a514e 72 (P 0x5852) (P 0x8178726f696452)),(P 0x9476706a645e5d5b585552),(P 0x8e78767573726763605d5a)],[(B 0x6963605d5a4c4b 72 (P 0x817b67664f) (B 0x66644f 87 (P 0x6a55) (B 0x6a 81 (K 0x5b58) (K 0x5b58)))),(B 0x7b69676663605a5752 81 (P 0x6c5e) (P 0x6f5b)),(K 0x706f6c63605e5d5a),(P 0x696461605d5a),(B 0x635d5a574b 72 (P 0x55524f) (B 0x69676652 66 (B 0x6d8d78644c 81 (P 0x5e) (B 0x72 87 (P 0x58) (X 0 LeafCert.inExtraK0))) (P 0x6d6c604c49)))]]

theorem checkHp0_p5_60 : checkHp0Cert (5) 0x240008201041040048041200201 60 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [66,72,81,87,102,105] hp0Cert_p5_60 = true := by rfl

def hp0Cert_p5_66 : List (List CertTree) :=
[[(P 0x585754),(P 0x726f69646361605d),(P 0x6a69646361605d)],[(P 0x6d6c69666463605d5a514e)]]

theorem checkHp0_p5_66 : checkHp0Cert (5) 0x240008201041040048041200201 66 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [72,81,87,102,105] hp0Cert_p5_66 = true := by rfl

def hp0Cert_p5_72 : List (List CertTree) :=
[[(P 0x6f6a67)],[(P 0x6c)]]

theorem checkHp0_p5_72 : checkHp0Cert (5) 0x240008201041040048041200201 72 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [81,87,102,105] hp0Cert_p5_72 = true := by rfl

def hp0Cert_p5_81 : List (List CertTree) :=
[[(P 0x6967666361)],[(P 0x757372706d67635d)]]

theorem checkHp0_p5_81 : checkHp0Cert (5) 0x240008201041040048041200201 81 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [87,102,105] hp0Cert_p5_81 = true := by rfl

def hp0Cert_p5_87 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p5_87 : checkHp0Cert (5) 0x240008201041040048041200201 87 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [102,105] hp0Cert_p5_87 = true := by rfl

def hp0Cert_p5_102 : List (List CertTree) :=
[[]]

theorem checkHp0_p5_102 : checkHp0Cert (5) 0x240008201041040048041200201 102 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [105] hp0Cert_p5_102 = true := by rfl

def hp0Cert_p5_105 : List (List CertTree) :=
[]

theorem checkHp0_p5_105 : checkHp0Cert (5) 0x240008201041040048041200201 105 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [] hp0Cert_p5_105 = true := by rfl

def hp1Cert_p6_5_24 : List CertTree :=
[]

theorem checkHp1_p6_5_24 : checkKAll (6) (35) 5 24 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 24)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_24 = true := by rfl

def hp1Cert_p6_5_26 : List CertTree :=
[]

theorem checkHp1_p6_5_26 : checkKAll (6) (37) 5 26 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 26)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (peelOutside (37) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_26 = true := by rfl

def hp1Cert_p6_5_29 : List CertTree :=
[(P 0x71)]

theorem checkHp1_p6_5_29 : checkKAll (6) (40) 5 29 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 29)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (peelOutside (40) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_29 = true := by rfl

def hp1Cert_p6_5_44 : List CertTree :=
[]

theorem checkHp1_p6_5_44 : checkKAll (6) (55) 5 44 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 44)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (peelOutside (55) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_44 = true := by rfl

def hp1Cert_p6_5_51 : List CertTree :=
[]

theorem checkHp1_p6_5_51 : checkKAll (6) (62) 5 51 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 51)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_51 = true := by rfl

def hp1Cert_p6_5_59 : List CertTree :=
[]

theorem checkHp1_p6_5_59 : checkKAll (6) (70) 5 59 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 59)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 59)) (peelOutside (70) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 59)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_59 = true := by rfl

def hp1Cert_p6_5_60 : List CertTree :=
[(P 0x62605f5d5a5857),(P 0x61),(P 0x6b5d),(P 0x6a6964605d5b5a)]

theorem checkHp1_p6_5_60 : checkKAll (6) (71) 5 60 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 60)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_60 = true := by rfl

def hp1Cert_p6_5_65 : List CertTree :=
[(P 0x635d5c5b5855514e),(P 0x6e645f5d5b5a56555251)]

theorem checkHp1_p6_5_65 : checkKAll (6) (76) 5 65 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 65)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_65 = true := by rfl

def hp1Cert_p6_5_66 : List CertTree :=
[(P 0x635d5c5a),(P 0x6b5d5a5857565554)]

theorem checkHp1_p6_5_66 : checkKAll (6) (77) 5 66 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 66)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_66 = true := by rfl

def hp1Cert_p6_5_71 : List CertTree :=
[(P 0x6f68655c5958565552514e4b),(B 0x595855535251504e4b4342 24 (P 0x47) D),(P 0x68605d5a5955525150)]

theorem checkHp1_p6_5_71 : checkKAll (6) (82) 5 71 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 71)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_71 = true := by rfl

def hp1Cert_p6_5_74 : List CertTree :=
[(P 0x67615e5856514f4e4d),(P 0x906c5a585756514f4e4d),(P 0x735b585655),(P 0x72635a5655),(B 0x56554f4e4d 59 (P 0x5e58) (B 0xa6646258 29 D (P 0x61)))]

theorem checkHp1_p6_5_74 : checkKAll (6) (85) 5 74 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 74)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_74 = true := by rfl

def hp1Cert_p6_5_80 : List CertTree :=
[(P 0x625f5d5551504e),(B 0x73625f515047 26 (P 0xa36764584c49) (B 0xafa6a376674c 24 (P 0x4a) (B 0 60 (P 0x4b) D))),(P 0x5c5755),(B 0x504c4b494746 15 (P 0x534d44) (B 0x659d735f 29 D (B 0x52 44 (P 0x5e55) (B 0xa35e 26 D (P 0x6a)))))]

theorem checkHp1_p6_5_80 : checkKAll (6) (91) 5 80 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 80)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_80 = true := by rfl

def hp1Cert_p6_5_81 : List CertTree :=
[(P 0x57),(P 0x685e),(P 0x5a5754),(P 0x6d5a),(P 0x5a5754),(P 0x7a5b54),(P 0x57),(B 0x62544f4e4b 24 (P 0x7b6865) (P 0x7168)),(B 0x62544f4e4b49484645 15 (P 0x4d) (P 0x6b5c))]

theorem checkHp1_p6_5_81 : checkKAll (6) (92) 5 81 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 81)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 81)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 81)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_81 = true := by rfl

def hp1Cert_p6_5_86 : List CertTree :=
[(P 0x6f6556504e4b4a49474643423c),(B 0x675958514b4a49464342413c 60 (P 0x4e3f) D),(B 0x7659514b4a434241 26 D (P 0x555249)),(P 0x595551),(B 0x73595855514b4a4946434241403c 29 (P 0x5e3d) (P 0x6d673d)),(B 0x59554b4a4642413c 26 (B 0x747364585149433a 59 D (B 0x40 29 (P 0x3d) (P 0x70))) (P 0x73b5a6946f6561493a)),(B 0x594a4442413c3733 24 (P 0x565551504f4b38) (B 0x6856 60 (P 0x5d574f3f) D)),(B 0x63564f4e4b4a484643 24 (P 0x50) (P 0x65))]

theorem checkHp1_p6_5_86 : checkKAll (6) (97) 5 86 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 86)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_86 = true := by rfl

def hp1Cert_p6_5_99 : List CertTree :=
[(P 0x5d534e494743423e38343330),(P 0x4a4943423a),(B 0x51af7b5d574e4843423a 65 (P 0x766b554f) (B 0xa967 66 (P 0x827a7245) (P 0x76725e45))),(B 0x5d4e49484342 51 (P 0x52) (P 0x54)),(P 0x4f4e),(P 0x4e),(P 0x4f4e),(P 0x665e4f4e4948),(P 0x5d564e49484342),(P 0x957a716b625c58504e4943423d3a),(B 0x4e4843423a 26 D (B 0x5139 65 (P 0x605f46) (B 0x46 66 (P 0xa3847a5d45) (B 0x45 74 (P 0x8f767571686256) (B 0x3d 44 D (B 0 60 (P 0x5d4b) (B 0x634b 80 (P 0x49) (B 0x5b 71 (P 0x40) (P 0x64)))))))))]

theorem checkHp1_p6_5_99 : checkKAll (6) (110) 5 99 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 99)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 99)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_99 = true := by rfl

def hp1Cert_p6_5_110 : List CertTree :=
[(P 0x5f5d4e49474443413e3c3a383734),(B 0xb6ada77b504e413c3733322e2d2c2824 60 (P 0x3f) (P 0x6f6b5c)),(B 0x49444342413e3c3a343332 60 (P 0x67605f50) D),(B 0x4d413e3c33322e2d2928 60 (P 0x5c554f46443f) D),(B 0x42413e3c37 60 (P 0x3f) D),(B 0xb27367645b4942413e3c 29 D (P 0x55523d)),(B 0x6155bb674942413e3c3a37 60 (P 0x3f) D),(B 0x49444342413e 60 (P 0x4b) D),(B 0x42413e3d3c33322e2d 60 (P 0x574b4944433f) D),(P 0x4d4b4544),(B 0x4d413e3c3733322e2d2b2928 60 (P 0x5c554f4644433f) D),(B 0x5d534e4944423e3a343332302d2b292825 66 (P 0x86776c6b) (P 0x63605c43c1bf77))]

theorem checkHp1_p6_5_110 : checkKAll (6) (121) 5 110 (Nat.land 0x4008004304861808100025008820 (rangeMask 5 110)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_5_110 = true := by rfl

def hp0Cert_p6_5 : List (List CertTree) := [hp1Cert_p6_5_24,hp1Cert_p6_5_26,hp1Cert_p6_5_29,hp1Cert_p6_5_44,hp1Cert_p6_5_51,hp1Cert_p6_5_59,hp1Cert_p6_5_60,hp1Cert_p6_5_65,hp1Cert_p6_5_66,hp1Cert_p6_5_71,hp1Cert_p6_5_74,hp1Cert_p6_5_80,hp1Cert_p6_5_81,hp1Cert_p6_5_86,hp1Cert_p6_5_99,hp1Cert_p6_5_110]

theorem checkHp0_p6_5 : checkHp0Cert (6) 0x4008004304861808100025008820 5 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [11,15,24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_5 = true := by
  unfold hp0Cert_p6_5
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_5_110 ?_
  rfl

def hp1Cert_p6_11_15 : List CertTree :=
[]

theorem checkHp1_p6_11_15 : checkKAll (6) (32) 11 15 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 15)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (peelOutside (32) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_15 = true := by rfl

def hp1Cert_p6_11_24 : List CertTree :=
[(P 0x6b6a)]

theorem checkHp1_p6_11_24 : checkKAll (6) (41) 11 24 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 24)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_24 = true := by rfl

def hp1Cert_p6_11_26 : List CertTree :=
[]

theorem checkHp1_p6_11_26 : checkKAll (6) (43) 11 26 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 26)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (peelOutside (43) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_26 = true := by rfl

def hp1Cert_p6_11_29 : List CertTree :=
[(P 0x6b6a),(P 0x64)]

theorem checkHp1_p6_11_29 : checkKAll (6) (46) 11 29 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 29)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (peelOutside (46) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_29 = true := by rfl

def hp1Cert_p6_11_44 : List CertTree :=
[(P 0x6c)]

theorem checkHp1_p6_11_44 : checkKAll (6) (61) 11 44 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 44)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_44 = true := by rfl

def hp1Cert_p6_11_51 : List CertTree :=
[(P 0x695c),(B 0x74696764626054 24 (P 0x61) D)]

theorem checkHp1_p6_11_51 : checkKAll (6) (68) 11 51 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 51)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_51 = true := by rfl

def hp1Cert_p6_11_59 : List CertTree :=
[(P 0x6c6362615f5e),(P 0x787572676665605c5b5854534c4b)]

theorem checkHp1_p6_11_59 : checkKAll (6) (76) 11 59 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 59)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_59 = true := by rfl

def hp1Cert_p6_11_60 : List CertTree :=
[(P 0x6c635f5e5d),(P 0x5c5b5a5857),(P 0x6764605e5b5a5857),(P 0x615e5d5b5857),(P 0x62605d5b5a57),(B 0x77736c69605d5a5857 29 (P 0x61) (P 0x54)),(B 0x9a987773716c5d5a57534c 15 (P 0x46) (P 0x72655c58))]

theorem checkHp1_p6_11_60 : checkKAll (6) (77) 11 60 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 60)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_60 = true := by rfl

def hp1Cert_p6_11_65 : List CertTree :=
[(P 0x63),(B 0x73716e6c5f5d5b585756554d46 24 (P 0x4a) (P 0x786b))]

theorem checkHp1_p6_11_65 : checkKAll (6) (82) 11 65 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 65)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_65 = true := by rfl

def hp1Cert_p6_11_66 : List CertTree :=
[(P 0x716e6c625f5a5741),(P 0x706b6461),(B 0x77715b58575554514c4543 24 (P 0x615e46) D),(B 0x9e956f585756555452514d45403c 15 (P 0x5c5b) (P 0x6b5f5b))]

theorem checkHp1_p6_11_66 : checkKAll (6) (83) 11 66 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 66)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_66 = true := by rfl

def hp1Cert_p6_11_71 : List CertTree :=
[(B 0xa69471595851504c4742 24 (P 0x41) D),(B 0x67655958575451504c4947453a 24 (P 0x5c41) D)]

theorem checkHp1_p6_11_71 : checkKAll (6) (88) 11 71 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 71)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_71 = true := by rfl

def hp1Cert_p6_11_74 : List CertTree :=
[(B 0x6254534f 60 (P 0x996f635e5751) (P 0x6c57)),(P 0x6362615e5c),(P 0x81786f6e6c68625d5a57564d4944),(B 0x715857564d494844 26 (P 0x43) (B 0x67644c 44 (P 0x5552) (B 0x52 24 (P 0x5c41) (B 0 60 (B 0x736e5d42 29 (P 0x664f46) (P 0x4f46)) D)))),(P 0x6866625a5754),(B 0x595250 15 (P 0x534d) (P 0x7365646255))]

theorem checkHp1_p6_11_74 : checkKAll (6) (91) 11 74 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 74)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_74 = true := by rfl

def hp1Cert_p6_11_80 : List CertTree :=
[(B 0x62544f4d4948 60 (P 0x996f6c635751) (P 0x6c57)),(P 0x7b68625c5b5654),(B 0x676362585751504c494847463e 29 D (P 0x6a5540)),(B 0x625a55545049473e 60 (P 0x665d5c57423f) D),(P 0x5f5d5c5b575554504c494746),(B 0x76676458575551504c49484746433e 29 (P 0x736654) (P 0x40)),(B 0x625550494847463e39 60 (P 0x7a736c5f5d5742) (B 0x735f42 24 (P 0x3b) D))]

theorem checkHp1_p6_11_80 : checkKAll (6) (97) 11 80 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 80)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_80 = true := by rfl

def hp1Cert_p6_11_81 : List CertTree :=
[(B 0x534b4832 65 (P 0x5b5a524c) (P 0x966c5f)),(P 0x7b6b68615c5b5a55),(B 0x615a 26 D (P 0x957651)),(P 0x5b5a),(B 0x7a6e645f584d464542403d 60 (P 0x3f) D),(P 0x7a6759585451504c4945423d3a36),(B 0x624b 24 (P 0x7b5c5a5655) (B 0xa9686556 51 (P 0x7160) (P 0x7771))),(B 0x494543423e362d 15 (P 0x6f625a534d4b48462f2e) (B 0x462e 24 (P 0x6f625c5b5a56504b4837) (B 0x5f50 60 (P 0x6f69615c5b5a4f4b483f) D)))]

theorem checkHp1_p6_11_81 : checkKAll (6) (98) 11 81 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 81)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_81 = true := by rfl

def hp1Cert_p6_11_86 : List CertTree :=
[(B 0x5348474443 24 D (P 0x6c5f594a)),(P 0x7b5c5b565554504d),(B 0x5e59585651 60 (P 0x5a) D),(B 0x76615c5b565554 60 (P 0x5d) D),(P 0x5b58565554),(B 0x5e59565551 60 (P 0x5a) D),(B 0x6254 24 (P 0x7b685c55504a) (B 0x5c4a 60 (P 0x5d5b57) D)),(B 0x48464543 24 (P 0x7b5c55504a) (B 0x5c59564a 51 (P 0x6560) (P 0x6b65)))]

theorem checkHp1_p6_11_86 : checkKAll (6) (103) 11 86 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 86)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_86 = true := by rfl

def hp1Cert_p6_11_99 : List CertTree :=
[(B 0x534d494543424140 80 (P 0x545150) (P 0x6762584c)),(B 0x655c564d4a4943 26 (P 0x60) (P 0x51)),(B 0x5d43 60 (P 0x7269a79e6760afa1a06c48) (B 0x60 74 (P 0x65aca2a07671625149) (B 0 24 (P 0x726b674cb0af5c58575652514a40) (B 0x5140 65 (P 0x9a997a736f6e674d49) (B 0 71 (P 0x746f6867654f4947) (B 0xb067 80 (P 0x5755504946) (B 0xaf7658 29 (P 0x6361574542) (B 0 81 (B 0x57544f4542 44 D (P 0x70)) (B 0xac574f453d 51 (B 0x72 44 D (B 0 59 (B 0 66 (K 0) (P 0x54)) (P 0x5b))) (P 0x8b72)))))))))),(P 0xa9957569665a545149484645434240),(P 0x625451),(P 0x625a5451),(P 0x5150),(B 0xa26252514d 24 (P 0x59) (P 0x65)),(P 0x5f5c5150),(B 0x5a545149484645434240 24 (P 0x4a) (B 0x4f 44 (P 0x5e) (P 0x75))),(P 0x6b65605c59564a49484643)]

theorem checkHp1_p6_11_99 : checkKAll (6) (116) 11 99 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 99)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 99)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_99 = true := by rfl

def hp1Cert_p6_11_110 : List CertTree :=
[(P 0x9963aba75453444342413e3a373433),(B 0x4948444342413e 60 (P 0x6b5f) D),(B 0x4d46444241403e 60 (P 0x5c) D),(P 0x5b),(B 0x76 44 (P 0x6d4c) (P 0x704c)),(P 0x4d4b),(B 0x554d494644 60 (P 0x5c) D),(P 0x635c514945444342413e3a)]

theorem checkHp1_p6_11_110 : checkKAll (6) (127) 11 110 (Nat.land 0x4008004304861808100025008820 (rangeMask 11 110)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 110)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 110)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_11_110 = true := by rfl

def hp0Cert_p6_11 : List (List CertTree) := [hp1Cert_p6_11_15,hp1Cert_p6_11_24,hp1Cert_p6_11_26,hp1Cert_p6_11_29,hp1Cert_p6_11_44,hp1Cert_p6_11_51,hp1Cert_p6_11_59,hp1Cert_p6_11_60,hp1Cert_p6_11_65,hp1Cert_p6_11_66,hp1Cert_p6_11_71,hp1Cert_p6_11_74,hp1Cert_p6_11_80,hp1Cert_p6_11_81,hp1Cert_p6_11_86,hp1Cert_p6_11_99,hp1Cert_p6_11_110]

theorem checkHp0_p6_11 : checkHp0Cert (6) 0x4008004304861808100025008820 11 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [15,24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_11 = true := by
  unfold hp0Cert_p6_11
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_11_110 ?_
  rfl

def hp1Cert_p6_15_26 : List CertTree :=
[]

theorem checkHp1_p6_15_26 : checkKAll (6) (47) 15 26 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 26)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_26 = true := by rfl

def hp1Cert_p6_15_29 : List CertTree :=
[(P 0x786d)]

theorem checkHp1_p6_15_29 : checkKAll (6) (50) 15 29 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 29)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_29 = true := by rfl

def hp1Cert_p6_15_44 : List CertTree :=
[]

theorem checkHp1_p6_15_44 : checkKAll (6) (65) 15 44 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 44)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_44 = true := by rfl

def hp1Cert_p6_15_59 : List CertTree :=
[(P 0x6e6b656462615f5e5c58),(P 0x696765615f5e5c)]

theorem checkHp1_p6_15_59 : checkKAll (6) (80) 15 59 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 59)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_59 = true := by rfl

def hp1Cert_p6_15_60 : List CertTree :=
[(P 0x6f62605f5d)]

theorem checkHp1_p6_15_60 : checkKAll (6) (81) 15 60 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_60 = true := by rfl

def hp1Cert_p6_15_65 : List CertTree :=
[(P 0x6f6b68625f5e5c5855534f4c49),(P 0x6b5f5a58565553)]

theorem checkHp1_p6_15_65 : checkKAll (6) (86) 15 65 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 65)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_65 = true := by rfl

def hp1Cert_p6_15_66 : List CertTree :=
[(P 0x69625f)]

theorem checkHp1_p6_15_66 : checkKAll (6) (87) 15 66 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (87) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_66 = true := by rfl

def hp1Cert_p6_15_71 : List CertTree :=
[(P 0x6f6e6c6b6865625f5c59534d4644),(P 0x5a595453),(P 0x716e6865625f5c595855504f4c494644)]

theorem checkHp1_p6_15_71 : checkKAll (6) (92) 15 71 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 71)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_71 = true := by rfl

def hp1Cert_p6_15_74 : List CertTree :=
[(P 0x6e6864625f5c58565553524f4d4947),(P 0x63625e),(P 0x62615e),(B 0x625e5c585655524f4d 44 (P 0x695b) (P 0x78715b)),(P 0x62615e),(P 0x6f6864625e5c58565553524f4d4c49),(B 0x62 24 D (P 0x68615e)),(P 0x6b6865625f5c585653525043)]

theorem checkHp1_p6_15_74 : checkKAll (6) (95) 15 74 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 74)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_74 = true := by rfl

def hp1Cert_p6_15_80 : List CertTree :=
[(P 0x807e7b74716b6865625f5e5c53504f4d49474441403a),(P 0x6258),(P 0xa09c958d86777371625f49474644),(P 0x706f6c69),(P 0xa3877a786f6b67625c5853504c4947444341),(P 0x625b58),(P 0x6f6b6865625f5e5c53504f4d49474644403d3a)]

theorem checkHp1_p6_15_80 : checkKAll (6) (101) 15 80 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 80)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_80 = true := by rfl

def hp1Cert_p6_15_81 : List CertTree :=
[(P 0x62615a5857),(B 0x67625a5753 24 D (P 0x7761)),(P 0x6f6762615a5857534d4c4b48)]

theorem checkHp1_p6_15_81 : checkKAll (6) (102) 15 81 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (102) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_81 = true := by rfl

def hp1Cert_p6_15_86 : List CertTree :=
[(B 0x7b6e6c65625f5c5956534d4a4744413e372f 71 (P 0x4334) (P 0x75746b34)),(P 0x57535251),(P 0x62585352),(P 0x5b5956554c4a4746444341),(B 0x89715f595655534f4c4a4644 44 (P 0x5e4b) (P 0x6b58)),(P 0x70695b58),(P 0x74716e6564625f5c5956534d4c4a464443413e37),(B 0x7b7768625f59534d4a474137 65 (P 0x6b56554c4643403a) (B 0x5646433a 51 (P 0x656148) (P 0x64616049))),(B 0x53524b47 24 D (P 0x75594a))]

theorem checkHp1_p6_15_86 : checkKAll (6) (107) 15 86 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 86)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 86)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 86)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_86 = true := by rfl

def hp1Cert_p6_15_99 : List CertTree :=
[(B 0x534d4c4947 26 (P 0x5148) (B 0x5548 81 D (B 0x4f 51 D (P 0x61)))),(P 0x676057514d4c49)]

theorem checkHp1_p6_15_99 : checkKAll (6) (120) 15 99 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 99)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_99 = true := by rfl

def hp1Cert_p6_15_110 : List CertTree :=
[(B 0xbbab7b5653504a474441403e3b3a38322f 80 (P 0x6f5c4c46) (P 0x625c4c)),(P 0x67636057514d494847464442413e),(P 0x4d),(P 0x5b),(P 0x5c5653524d494744413e),(P 0x534d47),(P 0x534d),(P 0x4d),(P 0x5c5653524d494744413e),(B 0x5f5c53504d474443413e3a 71 (P 0x40) (P 0x9e897a6b6255)),(P 0x6c655956534d4744413e),(P 0x67636057514d494847464442413e)]

theorem checkHp1_p6_15_110 : checkKAll (6) (131) 15 110 (Nat.land 0x4008004304861808100025008820 (rangeMask 15 110)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 110)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 110)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_15_110 = true := by rfl

def hp0Cert_p6_15 : List (List CertTree) := [hp1Cert_p6_15_26,hp1Cert_p6_15_29,hp1Cert_p6_15_44,hp1Cert_p6_15_59,hp1Cert_p6_15_60,hp1Cert_p6_15_65,hp1Cert_p6_15_66,hp1Cert_p6_15_71,hp1Cert_p6_15_74,hp1Cert_p6_15_80,hp1Cert_p6_15_81,hp1Cert_p6_15_86,hp1Cert_p6_15_99,hp1Cert_p6_15_110]

theorem checkHp0_p6_15 : checkHp0Cert (6) 0x4008004304861808100025008820 15 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_15 = true := by
  unfold hp0Cert_p6_15
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_44 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_15_110 ?_
  rfl

def hp1Cert_p6_24_26 : List CertTree :=
[]

theorem checkHp1_p6_24_26 : checkKAll (6) (56) 24 26 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 26)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 26)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 26)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_26 = true := by rfl

def hp1Cert_p6_24_29 : List CertTree :=
[]

theorem checkHp1_p6_24_29 : checkKAll (6) (59) 24 29 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 29)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_29 = true := by rfl

def hp1Cert_p6_24_44 : List CertTree :=
[]

theorem checkHp1_p6_24_44 : checkKAll (6) (74) 24 44 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 44)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_44 = true := by rfl

def hp1Cert_p6_24_59 : List CertTree :=
[(P 0x6b),(P 0x6361545350)]

theorem checkHp1_p6_24_59 : checkKAll (6) (89) 24 59 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 59)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_59 = true := by rfl

def hp1Cert_p6_24_60 : List CertTree :=
[(P 0x6b),(P 0x6f6b68)]

theorem checkHp1_p6_24_60 : checkKAll (6) (90) 24 60 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (90) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_60 = true := by rfl

def hp1Cert_p6_24_65 : List CertTree :=
[(P 0x51),(P 0x716d696665645f5e5c5855),(P 0x62),(P 0x68676564635f5c),(P 0x5755)]

theorem checkHp1_p6_24_65 : checkKAll (6) (95) 24 65 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 65)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_65 = true := by rfl

def hp1Cert_p6_24_66 : List CertTree :=
[(P 0x6b696664),(P 0x6966)]

theorem checkHp1_p6_24_66 : checkKAll (6) (96) 24 66 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_66 = true := by rfl

def hp1Cert_p6_24_71 : List CertTree :=
[(P 0x766463615c5956554f4d),(P 0x9e7a787774716b6864595855534d4746),(P 0x5d5c5a595655),(P 0x514f4d)]

theorem checkHp1_p6_24_71 : checkKAll (6) (101) 24 71 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 71)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 71)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 71)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_71 = true := by rfl

def hp1Cert_p6_24_74 : List CertTree :=
[(P 0x6b6862615c),(B 0x706b68626156555250 44 (P 0x54) (P 0x635e)),(P 0x74716b6a6862615c585655524f4c4a),(P 0x68666261),(P 0x716b686564625c5b595655)]

theorem checkHp1_p6_24_74 : checkKAll (6) (104) 24 74 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 74)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_74 = true := by rfl

def hp1Cert_p6_24_80 : List CertTree :=
[(P 0x605f),(P 0x706662615c5b5a5856),(P 0x66615f5c5b58565554504f4d4c4a),(P 0x7473655f5e5c585551504f4d4c4a46),(P 0x6f6b6564605f5e5c58504f4d4c4a49),(P 0x6261),(B 0xa37b75746b6865625f5c56504f4d46403e3b3a38 44 (P 0x786f6d) (P 0x78776f6d))]

theorem checkHp1_p6_24_80 : checkKAll (6) (110) 24 80 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 80)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_80 = true := by rfl

def hp1Cert_p6_24_81 : List CertTree :=
[(P 0x7566615c5a5755),(P 0x69615c5b5a57),(B 0x625c5b5856 29 (P 0x6f615a5554) (P 0x6f615a5554))]

theorem checkHp1_p6_24_81 : checkKAll (6) (111) 24 81 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 81)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_81 = true := by rfl

def hp1Cert_p6_24_86 : List CertTree :=
[(P 0x5e),(P 0x756661a69c7b5a5554504a464340),(P 0x6864605e5a595655),(P 0x77767364a39a897a6b655f59564d4a4746),(P 0x6ba39c9a9375746d68675d59564d4a47464340),(B 0xa2625c 71 (P 0x5e5b59) (B 0x685955 29 (P 0x70615b) (B 0 65 (P 0x5e5b) (B 0x5b 60 (P 0x6e60) (P 0x6a64))))),(B 0x69615c5b5a555452504240 71 D (P 0x6b59))]

theorem checkHp1_p6_24_86 : checkKAll (6) (116) 24 86 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 86)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_86 = true := by rfl

def hp1Cert_p6_24_99 : List CertTree :=
[(P 0x605655)]

theorem checkHp1_p6_24_99 : checkKAll (6) (129) 24 99 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 99)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (peelOutside (129) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_99 = true := by rfl

def hp1Cert_p6_24_110 : List CertTree :=
[(P 0x515024),(P 0x61b1a6a2a09e7b54504b4541403c3a37322e2c),(B 0x68625c5650464140 65 D (P 0x674d49)),(P 0x986a69655352504c4a46),(P 0x56504d4c),(P 0x534f4d),(P 0x68655653525046),(P 0x5c5650464140),(P 0x59565554504b4641),(B 0xa365b2a06c565041403e3a 71 (P 0x67664d47) (B 0x9a746b4f47 60 (B 0 74 (P 0x44) (P 0x52)) (P 0x5c))),(P 0x5651504f4d36322e2c)]

theorem checkHp1_p6_24_110 : checkKAll (6) (140) 24 110 (Nat.land 0x4008004304861808100025008820 (rangeMask 24 110)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 110)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_24_110 = true := by rfl

def hp0Cert_p6_24 : List (List CertTree) := [hp1Cert_p6_24_26,hp1Cert_p6_24_29,hp1Cert_p6_24_44,hp1Cert_p6_24_59,hp1Cert_p6_24_60,hp1Cert_p6_24_65,hp1Cert_p6_24_66,hp1Cert_p6_24_71,hp1Cert_p6_24_74,hp1Cert_p6_24_80,hp1Cert_p6_24_81,hp1Cert_p6_24_86,hp1Cert_p6_24_99,hp1Cert_p6_24_110]

theorem checkHp0_p6_24 : checkHp0Cert (6) 0x4008004304861808100025008820 24 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_24 = true := by
  unfold hp0Cert_p6_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_44 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_24_110 ?_
  rfl

def hp1Cert_p6_26_60 : List CertTree :=
[(P 0x6f6c696766605e55524f4e4c),(P 0x7a706a66646362605e5b5a54),(P 0x7b72716d6c69676361605e514f4e4c),(B 0x69a9937b77716f6e6c60534e4948 44 (P 0x5452514c) (P 0x74726b635a52))]

theorem checkHp1_p6_26_60 : checkKAll (6) (92) 26 60 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 60)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_60 = true := by rfl

def hp1Cert_p6_26_65 : List CertTree :=
[(B 0x7a766664605f564d4946454340 60 (P 0x6a655e4e4c483f) D),(P 0x948f7b7673716e6c676665605f5e4e4d4c49484643)]

theorem checkHp1_p6_26_65 : checkKAll (6) (97) 26 65 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 65)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_65 = true := by rfl

def hp1Cert_p6_26_66 : List CertTree :=
[]

theorem checkHp1_p6_26_66 : checkKAll (6) (98) 26 66 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 66)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_66 = true := by rfl

def hp1Cert_p6_26_71 : List CertTree :=
[(B 0x7668676059575250474643 60 (P 0x69655f4842) D),(P 0x5f5955504e)]

theorem checkHp1_p6_26_71 : checkKAll (6) (103) 26 71 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 71)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_71 = true := by rfl

def hp1Cert_p6_26_74 : List CertTree :=
[(B 0x60524d4440 60 (P 0x9c917a736d6c6665625e564f4b4842) D),(P 0x686765625c524d),(B 0x6762605b5756524d4644 60 (P 0x6f6e6c48) D),(B 0x7468676059524d444340 60 (P 0x5c4b4842) D)]

theorem checkHp1_p6_26_74 : checkKAll (6) (106) 26 74 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 74)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_74 = true := by rfl

def hp1Cert_p6_26_80 : List CertTree :=
[(B 0x5550473e3130 60 (P 0x6c605f5e5c403f39) D),(B 0x947b76726a6663625a58545251463e 59 (P 0x40) (P 0x73615e574c40)),(P 0x72716c676662605f5e58555251504e4c4846),(B 0x7b6f676663625857555149463e 44 (P 0x5250423d) (P 0x9d78735e524f4c3d)),(B 0xa38d7b6759463e3a37 60 (P 0x504e48423f39) D)]

theorem checkHp1_p6_26_80 : checkKAll (6) (112) 26 80 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 80)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_80 = true := by rfl

def hp1Cert_p6_26_81 : List CertTree :=
[(B 0x63605b5554 60 D D),(P 0x9a6f6a66636258514c),(P 0x5f5a585754),(P 0x78766e6a676663615f5a54514f4d4c),(P 0x7a67635958545149474645),(P 0x6360),(B 0x5854515046453e 60 (P 0x4e) D)]

theorem checkHp1_p6_26_81 : checkKAll (6) (113) 26 81 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 81)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_81 = true := by rfl

def hp1Cert_p6_26_86 : List CertTree :=
[(B 0x594a4138302e2b 60 (P 0x6c695c585655504e48423f3c) D),(B 0x5c595857524c4a4641 60 (P 0x504842) D),(P 0x504c4a),(P 0x706f64605957565552514f4c4a494643424140),(P 0x4342413d3a38),(B 0x68594a4138 60 (P 0x504846423f39) D),(P 0x65635c5958)]

theorem checkHp1_p6_26_86 : checkKAll (6) (118) 26 86 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 86)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_86 = true := by rfl

def hp1Cert_p6_26_99 : List CertTree :=
[(B 0x7b5d423c2e2b 86 (P 0x605c5a59585652514b49483431) (B 0x605231 80 (P 0x55514f4c4b494837) (B 0x583a 60 (P 0x8f6c514f4e48) (B 0x6c 65 (P 0x666461514f4b494846) (B 0x699e674b49 71 (P 0x6f61514c43) (B 0x706151 66 (P 0x48) (B 0x66 44 D (B 0 81 D (B 0 51 (P 0x57) (B 0x75 74 (P 0x543d) (B 0x3d 59 (X 0x4c (LeafCert.inLossNotExtra [14] [(47,[(-52,1)])] [47] [[(14,1),(17,1),(44,1),(47,2),(77,1),(87,1),(117,1)]])) (K 0x4c45)))))))))))),(B 0xa9957569605d57514b4948454342 66 (P 0x5e) (P 0x74725e)),(B 0x7771605d5856524948444342 44 (P 0x4f) (P 0x54)),(B 0x775d5853514948 44 (P 0x574f) (B 0x958e8874715a4f 51 (P 0x755e) (B 0x5e 60 (P 0x46) (K 0)))),(P 0x665d5853514948),(B 0x7771605d5856524948444342 44 (P 0x4f) (P 0x54)),(P 0x7671a96b625f5d575150),(B 0xa9957569605d57514b4948454342 59 (P 0x5e) (P 0x74725e)),(P 0x605c595756555251)]

theorem checkHp1_p6_26_99 : checkKAll (6) (131) 26 99 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 99)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 99)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_99 = true := by rfl

def hp1Cert_p6_26_110 : List CertTree :=
[(B 0x514f4d4b494644434241403e 44 (P 0x52) (B 0x4c 51 (P 0x5b5553) (B 0 60 (P 0x6e5c) (B 0 99 (P 0x5245) D)))),(B 0x514f4d 60 (P 0x5c) D),(B 0x737051 60 (P 0x50) D),(B 0x514d 60 (P 0x50) D),(B 0x64514d4c4948 60 (P 0x50) D),(P 0x6b5d5c585753514d494845444342413e3d3a)]

theorem checkHp1_p6_26_110 : checkKAll (6) (142) 26 110 (Nat.land 0x4008004304861808100025008820 (rangeMask 26 110)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_26_110 = true := by rfl

def hp0Cert_p6_26 : List (List CertTree) := [hp1Cert_p6_26_60,hp1Cert_p6_26_65,hp1Cert_p6_26_66,hp1Cert_p6_26_71,hp1Cert_p6_26_74,hp1Cert_p6_26_80,hp1Cert_p6_26_81,hp1Cert_p6_26_86,hp1Cert_p6_26_99,hp1Cert_p6_26_110]

theorem checkHp0_p6_26 : checkHp0Cert (6) 0x4008004304861808100025008820 26 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [29,44,51,59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_26 = true := by
  unfold hp0Cert_p6_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_26_110 ?_
  rfl

def hp1Cert_p6_29_60 : List CertTree :=
[(P 0x62),(P 0x73716f6d6c696866645d5755),(P 0x6f6c6b66645d5c575553524f4e)]

theorem checkHp1_p6_29_60 : checkKAll (6) (95) 29 60 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 60)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_60 = true := by rfl

def hp1Cert_p6_29_65 : List CertTree :=
[(P 0x65645f585756524f4d4c)]

theorem checkHp1_p6_29_65 : checkKAll (6) (100) 29 65 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 65)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_65 = true := by rfl

def hp1Cert_p6_29_66 : List CertTree :=
[]

theorem checkHp1_p6_29_66 : checkKAll (6) (101) 29 66 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 66)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_66 = true := by rfl

def hp1Cert_p6_29_71 : List CertTree :=
[(P 0x5f5d59575250)]

theorem checkHp1_p6_29_71 : checkKAll (6) (106) 29 71 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 71)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_71 = true := by rfl

def hp1Cert_p6_29_74 : List CertTree :=
[(P 0x5c56554f4e4d),(B 0xa97168676664625856524d49433d3c 60 (P 0x654b) D),(P 0x736b686759524d4946444337)]

theorem checkHp1_p6_29_74 : checkKAll (6) (109) 29 74 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 74)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 74)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 74)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_74 = true := by rfl

def hp1Cert_p6_29_80 : List CertTree :=
[(P 0x736b6764625f5a555452504f494745403e),(P 0x706f6964625f5b5a58555452504f49474543403e),(B 0x6b55504947403e3a 60 (P 0x423c) D)]

theorem checkHp1_p6_29_80 : checkKAll (6) (115) 29 80 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 80)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_80 = true := by rfl

def hp1Cert_p6_29_81 : List CertTree :=
[(B 0x726f69635a55544f4c46 51 (P 0x7875746660) (P 0x7697746a6662)),(P 0x88867a76736e615e5d5a5755544f4c),(B 0x65645a54504f474640 44 (P 0x7675726bac97696763) (P 0x68674c)),(B 0x97686562 60 (P 0x70) D),(B 0x9d62615f5c5a57 60 (P 0x69) D)]

theorem checkHp1_p6_29_81 : checkKAll (6) (116) 29 81 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 81)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 81)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 81)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_81 = true := by rfl

def hp1Cert_p6_29_86 : List CertTree :=
[(B 0x5a59413c3837 60 (P 0x575655544f4845403f) D),(P 0x50),(P 0x706f6d6764635e5a59585655544f4c4a46454341),(B 0x76bb9d9c6f675a5955413c3837 59 (P 0x494340) (P 0x70615856544f4b4340)),(B 0x413833 60 (P 0x69615c504b4a494543423f3c) D),(B 0x5a595655544a413c383634 60 (P 0x6b69615c574d48) D)]

theorem checkHp1_p6_29_86 : checkKAll (6) (121) 29 86 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 86)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_86 = true := by rfl

def hp1Cert_p6_29_99 : List CertTree :=
[(B 0x60553c 60 (P 0x645c54514e46) (B 0x46 65 (P 0x7473726f6e6764514b45) (B 0x4b 80 (P 0x5a58503a) (B 0x5849 71 (P 0x6159545143) (B 0x51 81 (P 0x666361575439) (B 0 66 (P 0x665e57544f48) (B 0 51 (P 0x716a66625753) (B 0x847566573d 74 (B 0x86776840 59 (X 0x5e4f LeafCert.inExtraK0) (X 0x4f45 LeafCert.inExtraK0)) (B 0x5440 59 (P 0x8b777263) (P 0x6d634f45)))))))))),(P 0x71625c5b585755535242),(B 0xa99588775b585554524b49 66 (P 0x4846) (B 0x6a4c 60 (P 0x4e46) (X 0x46 (LeafCert.inLossNotExtra [17] [(47,[(-52,1)])] [47] [[(17,1),(47,2),(77,1),(87,1),(117,1)]])))),(P 0x4e4c48),(P 0x6b675f585452514f4c4b),(P 0xac928887746d5e575552514f),(B 0x62585756555442 66 D (P 0x77684c48)),(P 0x5a),(P 0x63585755545251),(P 0x605c595855413c)]

theorem checkHp1_p6_29_99 : checkKAll (6) (134) 29 99 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 99)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_99 = true := by rfl

def hp1Cert_p6_29_110 : List CertTree :=
[(P 0x5b),(P 0x54),(P 0x5755534b4645),(P 0x5e534d4b4645413e)]

theorem checkHp1_p6_29_110 : checkKAll (6) (145) 29 110 (Nat.land 0x4008004304861808100025008820 (rangeMask 29 110)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_29_110 = true := by rfl

def hp0Cert_p6_29 : List (List CertTree) := [hp1Cert_p6_29_60,hp1Cert_p6_29_65,hp1Cert_p6_29_66,hp1Cert_p6_29_71,hp1Cert_p6_29_74,hp1Cert_p6_29_80,hp1Cert_p6_29_81,hp1Cert_p6_29_86,hp1Cert_p6_29_99,hp1Cert_p6_29_110]

theorem checkHp0_p6_29 : checkHp0Cert (6) 0x4008004304861808100025008820 29 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [44,51,59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_29 = true := by
  unfold hp0Cert_p6_29
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_29_110 ?_
  rfl

def hp1Cert_p6_44_60 : List CertTree :=
[(K 0x73706c6b6a6864636261605e5d5b5a575554),(B 0x8e8d7876757472706c6965605e5d5c57554f4e 51 (K 0x5452) (K 0x5452))]

theorem checkHp1_p6_44_60 : checkKAll (6) (110) 44 60 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 60)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_60 = true := by rfl

def hp1Cert_p6_44_65 : List CertTree :=
[(P 0x6c6b67655f5e5a58575655544f4e4d4c4643)]

theorem checkHp1_p6_44_65 : checkKAll (6) (115) 44 65 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 65)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 65)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 65)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_65 = true := by rfl

def hp1Cert_p6_44_66 : List CertTree :=
[]

theorem checkHp1_p6_44_66 : checkKAll (6) (116) 44 66 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 66)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 66)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 66)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_66 = true := by rfl

def hp1Cert_p6_44_71 : List CertTree :=
[(B 0x8f8e776f6867666259565554 60 (P 0x6c) D),(P 0x66656361605f5d5957555452504e4b4847)]

theorem checkHp1_p6_44_71 : checkKAll (6) (121) 44 71 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 71)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 71)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 71)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_71 = true := by rfl

def hp1Cert_p6_44_74 : List CertTree :=
[(B 0x777675714f4947 60 (P 0x6c625e5d544b) D),(P 0x7a78706c6b6865646362605e5d565554524f4e4d4b4944),(B 0xa173a39d8e75706f6b6968676362615f5e5856544f4c4b4640 60 (P 0x42) D),(B 0x6f6867593d3a 60 (P 0x9388857a78756d6c6b62605f5d5857504e4d42) D)]

theorem checkHp1_p6_44_74 : checkKAll (6) (124) 44 74 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 74)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_74 = true := by rfl

def hp1Cert_p6_44_80 : List CertTree :=
[(B 0x58494342 60 (P 0x62544b) D),(P 0x8e887a78736f6b6967646362615f5e5854504f4946),(P 0x78746f6a6463625f5e5854504f4b49),(P 0x555452504f4946),(B 0x8d75746f686759403e 59 (P 0x948e88857a78726d634f494643) (P 0x6d6a6463625d5c544f4c494643))]

theorem checkHp1_p6_44_80 : checkKAll (6) (130) 44 80 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 80)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 80)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 80)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_80 = true := by rfl

def hp1Cert_p6_44_81 : List CertTree :=
[(B 0x756f5749484442 60 (P 0x5452) D),(B 0x9375746f5755514f48 60 (B 0x7876726b61605c5a46 51 D (K 0x4c)) D),(B 0xad988d7a787675736f6e6c63615f57554f4c48 51 D (K 0x4d)),(P 0x66635ea7a1a0675d594842),(B 0x756f635749484442 60 (P 0x544d) D),(B 0x756f5748434239 71 (P 0x5140) (B 0x5f504f40 60 (B 0x9e987a7447 51 (P 0x52443e) (P 0x6a6463623e3d)) D))]

theorem checkHp1_p6_44_81 : checkKAll (6) (131) 44 81 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 81)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 81)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 81)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_81 = true := by rfl

def hp1Cert_p6_44_86 : List CertTree :=
[(P 0x69),(B 0x7873726d696563615c5b5958524f4c4b46 60 (P 0x44) D),(P 0x7674736f6d69686563615c5b5958524f4c4b46),(B 0x4b464241 60 (P 0x5044) D),(B 0x6f69646359564b4a464543 60 (P 0x6b4d) D)]

theorem checkHp1_p6_44_86 : checkKAll (6) (136) 44 86 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 86)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_86 = true := by rfl

def hp1Cert_p6_44_99 : List CertTree :=
[(B 0x6255534440 65 (P 0x52514b45) (B 0x674b 66 (B 0x7771665d4c 81 (P 0x48) (P 0x57)) (P 0x664c))),(B 0x6960554b 80 (P 0x8d868277646358545049) (B 0x5a49 60 (P 0x5f5c4d46) (B 0x5d 66 (P 0x717066636253) (B 0x66 74 (B 0xac86776d68655654 71 D (B 0 81 D (X 0 LeafCert.inExtraK0))) (P 0xa986776d656354))))),(P 0x7a7875736e6c666463605f5a58514b),(P 0x7562605e5d5b5a575553),(P 0x595250),(B 0x777068655e5d5a5857565554 71 (P 0x51) (X 0 LeafCert.inExtraK0)),(P 0x5c5a54504f),(P 0x72696663605d575551)]

theorem checkHp1_p6_44_99 : checkKAll (6) (149) 44 99 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 99)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_99 = true := by rfl

def hp1Cert_p6_44_110 : List CertTree :=
[(P 0x635a585554)]

theorem checkHp1_p6_44_110 : checkKAll (6) (160) 44 110 (Nat.land 0x4008004304861808100025008820 (rangeMask 44 110)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (peelOutside (160) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (6))))) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) hp1Cert_p6_44_110 = true := by rfl

def hp0Cert_p6_44 : List (List CertTree) := [hp1Cert_p6_44_60,hp1Cert_p6_44_65,hp1Cert_p6_44_66,hp1Cert_p6_44_71,hp1Cert_p6_44_74,hp1Cert_p6_44_80,hp1Cert_p6_44_81,hp1Cert_p6_44_86,hp1Cert_p6_44_99,hp1Cert_p6_44_110]

theorem checkHp0_p6_44 : checkHp0Cert (6) 0x4008004304861808100025008820 44 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [51,59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_44 = true := by
  unfold hp0Cert_p6_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p6_44_110 ?_
  rfl

def hp0Cert_p6_51 : List (List CertTree) :=
[[(K 0x736f6d6c6b6a69686564636261605d5b5a5756)],[(P 0x69686765646261605f5c)],[(P 0x7867666362615e59565553),(P 0x947a78716f6d6c6a686662615e5d5c59565553)],[(B 0x9786857877757471706d6b635e5653514f 60 (K 0x524d) D),(K 0x777372706f6e6b69656461605f5e5c5756534f),(B 0x8685807a777574716867594943 60 (P 0x61585756554d) D)],[(B 0x76726b58535149 60 (B 0x70686563615f5c5a56554c 71 (P 0x5247) (K 0x47)) D),(B 0xa685807a7772716f6d6c6b6865615d535049 65 (P 0x4d4c) (K 0x564c))],[(B 0x7557534b4948 60 (P 0x63625e5c5a56545246) D),(P 0x6463625f5e5c5a575453524f4948),(B 0x777675574948 60 (P 0x625446) D),(B 0x756b5749484442 60 (B 0x99938b776f696354 59 (P 0x45) (P 0x5c5a5346)) D)],[(B 0x74716c6b68656259534f4a47 65 (P 0x4b) (P 0x57)),(P 0x6b)],[(B 0x6763625d5c534847 80 (P 0x50) (B 0x5a58 81 (P 0x4f) (P 0x757472705b))),(B 0x95776261605d5c575352 71 (P 0x51) (P 0x8b726a)),(P 0x5958575352)],[(P 0x72646361),(B 0x9c686562585653524c4947 74 (P 0x7354) (P 0x8e77))]]

theorem checkHp0_p6_51 : checkHp0Cert (6) 0x4008004304861808100025008820 51 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [59,60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_51 = true := by rfl

def hp0Cert_p6_59 : List (List CertTree) :=
[[],[],[(P 0x6f6b6a69685c5b5a59555251)],[(B 0x8e78767473726f6d6c656362605f5d5c5a5651 71 (P 0x584f) (K 0x4f))],[(B 0x9388877473726f6d6963625f5e5a5855514d4c49 71 (P 0x524f) (K 0x4f))],[(B 0x7874726f6d5f5c57524b4847 71 (P 0x5150) (B 0x87737064615e504f 74 (K 0x544c) (K 0x544c))),(P 0x665d595751)],[(P 0x726e6d)],[(P 0x6547),(B 0x7771676463625d56534f 71 (P 0x51) (P 0x6661)),(P 0x7875726c696663605a),(P 0x6a686764635d),(P 0x6b676362605f5e5d5b5a),(P 0x72706c66656360)],[(P 0x6962615e),(P 0x63)]]

theorem checkHp0_p6_59 : checkHp0Cert (6) 0x4008004304861808100025008820 59 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [60,65,66,71,74,80,81,86,99,110] hp0Cert_p6_59 = true := by rfl

def hp0Cert_p6_60 : List (List CertTree) :=
[[],[],[(K 0x9d98857877726f6e6d6968656462615f5e5c5756504f4c),(K 0x73706d6b6a6866656462615f5e5c5b58565552504f4d4c49)],[(X 0x7673716e6a696261605c5b58565552504d (LeafCert.neither [59,39] [(54,[(-26,1)])] [59,39] [[(54,1),(59,1),(72,1),(74,1),(77,1),(92,1)],[(39,1),(44,1),(54,-1),(72,-1),(74,-1),(77,-1),(87,1),(107,1)]] 0x100025000840000000000000 1 [(-26,4)])),(P 0x66655d5c59585552)],[(P 0x56504f),(P 0x6651),(B 0x7a776f6e6362615f5c5a5754524f 71 (P 0x5150) (K 0x655e5b50)),(B 0x918988877473726e6963625f5e5a58544f4d48 65 (P 0x56504b) (B 0x4b 71 (P 0x5150) (K 0x50)))],[(P 0x6054)],[(P 0x6562),(P 0x6a686562605f5b585453),(P 0x64625f5c5b5a),(P 0x63615f5c),(P 0x605e)]]

theorem checkHp0_p6_60 : checkHp0Cert (6) 0x4008004304861808100025008820 60 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [65,66,71,74,80,81,86,99,110] hp0Cert_p6_60 = true := by rfl

def hp0Cert_p6_65 : List (List CertTree) :=
[[(P 0x62),(P 0x787775746f6c696463605855),(P 0x6b6967646361605f)],[(P 0x6964),(P 0x6a),(P 0x6b676261)]]

theorem checkHp0_p6_65 : checkHp0Cert (6) 0x4008004304861808100025008820 65 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [66,71,74,80,81,86,99,110] hp0Cert_p6_65 = true := by rfl

def hp0Cert_p6_66 : List (List CertTree) :=
[[(P 0x6867666261575653)],[(P 0x6a)]]

theorem checkHp0_p6_66 : checkHp0Cert (6) 0x4008004304861808100025008820 66 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [71,74,80,81,86,99,110] hp0Cert_p6_66 = true := by rfl

def hp0Cert_p6_71 : List (List CertTree) :=
[[(P 0x7a78756f6d6c665e5554),(P 0x7472706d6b6766605e5b5a),(P 0x6362),(P 0x6b67666560)],[(P 0x6a),(P 0x6b67)]]

theorem checkHp0_p6_71 : checkHp0Cert (6) 0x4008004304861808100025008820 71 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [74,80,81,86,99,110] hp0Cert_p6_71 = true := by rfl

def hp0Cert_p6_74 : List (List CertTree) :=
[[(P 0x6b)],[]]

theorem checkHp0_p6_74 : checkHp0Cert (6) 0x4008004304861808100025008820 74 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [80,81,86,99,110] hp0Cert_p6_74 = true := by rfl

def hp0Cert_p6_80 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p6_80 : checkHp0Cert (6) 0x4008004304861808100025008820 80 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [81,86,99,110] hp0Cert_p6_80 = true := by rfl

def hp0Cert_p6_81 : List (List CertTree) :=
[[]]

theorem checkHp0_p6_81 : checkHp0Cert (6) 0x4008004304861808100025008820 81 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [86,99,110] hp0Cert_p6_81 = true := by rfl

def hp0Cert_p6_86 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p6_86 : checkHp0Cert (6) 0x4008004304861808100025008820 86 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [99,110] hp0Cert_p6_86 = true := by rfl

def hp0Cert_p6_99 : List (List CertTree) :=
[[]]

theorem checkHp0_p6_99 : checkHp0Cert (6) 0x4008004304861808100025008820 99 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [110] hp0Cert_p6_99 = true := by rfl

def hp0Cert_p6_110 : List (List CertTree) :=
[]

theorem checkHp0_p6_110 : checkHp0Cert (6) 0x4008004304861808100025008820 110 (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) [] hp0Cert_p6_110 = true := by rfl

def treeCert_p6 : List (List (List CertTree)) := [hp0Cert_p6_5,hp0Cert_p6_11,hp0Cert_p6_15,hp0Cert_p6_24,hp0Cert_p6_26,hp0Cert_p6_29,hp0Cert_p6_44,hp0Cert_p6_51,hp0Cert_p6_59,hp0Cert_p6_60,hp0Cert_p6_65,hp0Cert_p6_66,hp0Cert_p6_71,hp0Cert_p6_74,hp0Cert_p6_80,hp0Cert_p6_81,hp0Cert_p6_86,hp0Cert_p6_99,hp0Cert_p6_110]

theorem checkTree_p6 : checkForSCert (6) (inExtraK0 (6)) (inExtra (6)) (inLoss (6)) treeCert_p6 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(6 : Int))) = 0x4008004304861808100025008820 := by rfl
  have hA : (Nat.land 0x4008004304861808100025008820 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x4008004304861808100025008820 = [5,11,15,24,26,29,44,51,59,60,65,66,71,74,80,81,86,99,110] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p6
  refine checkForSCertLoop_cons checkHp0_p6_5 ?_
  refine checkForSCertLoop_cons checkHp0_p6_11 ?_
  refine checkForSCertLoop_cons checkHp0_p6_15 ?_
  refine checkForSCertLoop_cons checkHp0_p6_24 ?_
  refine checkForSCertLoop_cons checkHp0_p6_26 ?_
  refine checkForSCertLoop_cons checkHp0_p6_29 ?_
  refine checkForSCertLoop_cons checkHp0_p6_44 ?_
  refine checkForSCertLoop_cons checkHp0_p6_51 ?_
  refine checkForSCertLoop_cons checkHp0_p6_59 ?_
  refine checkForSCertLoop_cons checkHp0_p6_60 ?_
  refine checkForSCertLoop_cons checkHp0_p6_65 ?_
  refine checkForSCertLoop_cons checkHp0_p6_66 ?_
  refine checkForSCertLoop_cons checkHp0_p6_71 ?_
  refine checkForSCertLoop_cons checkHp0_p6_74 ?_
  refine checkForSCertLoop_cons checkHp0_p6_80 ?_
  refine checkForSCertLoop_cons checkHp0_p6_81 ?_
  refine checkForSCertLoop_cons checkHp0_p6_86 ?_
  refine checkForSCertLoop_cons checkHp0_p6_99 ?_
  refine checkForSCertLoop_cons checkHp0_p6_110 ?_
  rfl

end Gk04
