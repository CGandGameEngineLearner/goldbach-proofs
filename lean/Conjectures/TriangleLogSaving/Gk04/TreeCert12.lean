import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m27_29_84 : List CertTree :=
[(B 0x57514b3f39 66 (P 0x58554c4845) (B 0x6966544c4845 71 (P 0x5d50) (P 0x675d43))),(P 0x6252494542403f3a),(P 0x5c585453514f4945),(B 0x7f5f5a49 32 D (P 0x48)),(P 0x5d59555452504947),(P 0x726b666260564d49443f3a),(B 0x9d6b534a413f33 66 (B 0x5f5a3c 32 (P 0x4543) (P 0x575148)) (P 0x66625f5a45)),(B 0x5a4b463f39 66 D (B 0x45 44 D (B 0x48 71 (P 0x43) (B 0 59 (B 0x84655751 74 D (B 0x66 77 (P 0x3a) (X 0 LeafCert.inExtraK0))) (B 0x514f4c 77 (B 0x696341 74 (X 0 LeafCert.inExtraK0) (P 0x3d)) (B 0x69633a 74 (P 0x3d) (X 0 LeafCert.inExtraK0)))))))]

theorem checkHp1_m27_29_84 : checkKAll (-27) (86) 29 84 (Nat.land 0x800808105224840a00100120000000 (rangeMask 29 84)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_29_84 = true := by rfl

def hp1Cert_m27_29_86 : List CertTree :=
[(B 0x6b55514a46413f38 44 (P 0x4039) (B 0x54 71 D (B 0x43 81 (B 0x655b39 74 D (B 0x66 32 (P 0x34) (B 0 66 D (B 0 77 (P 0x3a) (X 0 LeafCert.inExtraK0))))) (P 0x68665b39))))]

theorem checkHp1_m27_29_86 : checkKAll (-27) (88) 29 86 (Nat.land 0x800808105224840a00100120000000 (rangeMask 29 86)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_29_86 = true := by rfl

def hp1Cert_m27_29_92 : List CertTree :=
[(B 0x443c3b3732 84 (B 0x4c493f33 81 (B 0x6854484336 66 (P 0x45) (P 0x5f50)) (P 0x6254534b36)) D),(B 0x443b3734 44 (P 0x5049424039) (B 0 71 (P 0x5d55545343) (B 0 77 (P 0x4f493a39) (B 0 81 (B 0x5a544b3936 66 D (B 0x634845 74 (P 0x3d) (B 0 59 (X 0x49 LeafCert.inExtraK0) (X 0x49 LeafCert.inExtraK0)))) (B 0x545348403936 66 (P 0x5a575045) (P 0x6257504f45)))))),(B 0x5c4946443b373432 84 (B 0x6b5133 66 (P 0x6a92665350) (B 0x54535045 81 (B 0x39 44 D (B 0 71 D (B 0 74 D (B 0 77 D (X 0 LeafCert.inExtraK0))))) (P 0x36))) D)]

theorem checkHp1_m27_29_92 : checkKAll (-27) (94) 29 92 (Nat.land 0x800808105224840a00100120000000 (rangeMask 29 92)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_29_92 = true := by rfl

def hp1Cert_m27_29_99 : List CertTree :=
[(B 0x423c37302a 86 (P 0x5d5c524b464138) (B 0x5d3431 44 (P 0x49) (B 0 84 (P 0x4933) (B 0 81 (P 0x4f4b4836) (B 0x57524b39 77 (P 0x84625b4f413a) (P 0x8e673a)))))),(B 0x6b605d5451423a3633302e2b 74 (P 0x494434) (B 0x9252 77 (P 0x4941) (P 0x8e7f62))),(P 0x4e4847),(P 0x94605c534f3d),(P 0x4948),(P 0x4e4847),(P 0x8166625d4d443d36),(P 0x578f69534b4a4136),(B 0x8f695a4b4639 77 (P 0x5f5341) (B 0x5f 44 (B 0x5b5440 59 D (B 0 66 (B 0 74 (P 0x3d) (X 0 LeafCert.inExtraK0)) (P 0x45))) (P 0x5854))),(B 0x6b605d51423a3633302e2b 74 (P 0x494434) (B 0x925452 66 (P 0x4c48) (P 0x8e7f624c))),(P 0x5d5755524f4c4a4846434241393834),(B 0x53443b393432302e 86 (P 0x5d5c524f4846434231) (B 0x5631 59 (P 0x4c42) (B 0x42 57 (P 0x51504947) (B 0 71 (P 0x51504e) (B 0x40 74 (P 0x52513d) (P 0x63513d))))))]

theorem checkHp1_m27_29_99 : checkKAll (-27) (101) 29 99 (Nat.land 0x800808105224840a00100120000000 (rangeMask 29 99)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_29_99 = true := by rfl

def hp1Cert_m27_29_107 : List CertTree :=
[(B 0x47443c37352c2a28252322 44 D (B 0 92 (P 0x2b) (B 0x2e 81 (P 0x695a504b) (B 0x4b 84 (P 0x545333) (B 0x33 99 (P 0x6258574f423924) D))))),(B 0x975849444241 59 D (P 0x6a)),(B 0x3534 81 (B 0x5a544b3936 66 D (B 0x4541 44 D (B 0 71 (P 0x43) (B 0 74 (B 0x6640 59 D (B 0 77 (X 0 LeafCert.inExtraK0) (P 0x3a))) (B 0x6640 77 (P 0x6358) (B 0 59 (X 0x3a LeafCert.inExtraK0) (X 0x3a LeafCert.inExtraK0))))))) (P 0x8171685448443936)),(B 0x473534 71 (P 0x554644434039) (B 0x5246 84 (B 0x826b5133 66 (P 0x6a66454441) (B 0x454441 74 D (B 0x66 81 (B 0x39 44 D (B 0 77 (P 0x3a) (X 0 LeafCert.inExtraK0))) (P 0x36)))) D)),(B 0x9749444241 84 (P 0x45) D),(B 0x47443935342e2c2a282725 86 (P 0x605d4342) (B 0x31 57 (P 0x4d4942413d3a38) (B 0 71 (P 0x555146) (B 0 59 (P 0x656042) (B 0x42 74 (P 0x615140) (B 0x4f976051 81 (B 0x4836 66 (B 0x66 44 (B 0 77 D (B 0 84 (B 0 92 (X 0 LeafCert.inExtraK0) (P 0x2b)) (P 0x33))) (P 0x57)) (P 0x41)) (P 0x62483d36)))))))]

theorem checkHp1_m27_29_107 : checkKAll (-27) (109) 29 107 (Nat.land 0x800808105224840a00100120000000 (rangeMask 29 107)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_29_107 = true := by rfl

def hp1Cert_m27_29_119 : List CertTree :=
[(B 0x3c3b2a25201b171312 57 (P 0x68504eb8b05c4d47382c29) (B 0x3829 107 (P 0x524ca3433a37353319) (B 0x4b4a28 66 (P 0x4c49433a373532) (B 0x59 81 (P 0x6563625a4139) (B 0 84 (P 0x4c49433a373633) (B 0 99 (P 0x4543423a372421) D)))))),(B 0x403b35312a252422201f 57 (P 0x9692544d47443829) (B 0x3829 66 (P 0x4a413332) (B 0x4a 84 (P 0x9e9488856b5c54443f) (B 0x44 99 (P 0x39302e21) D)))),(B 0x39382b29 84 (P 0x47433f3e33302a) D),(P 0x47433f3e393833302e2b),(B 0xa66a55524f4a48433b393834 74 (P 0x46) (P 0x9149)),(B 0x38302b29242221201c 57 (P 0x413d3a2c2a2523) (B 0xb2ada39e9c4d 66 (P 0x695348454335) (P 0x6b5d564535))),(B 0x443b3a3835331f1c1917 44 (P 0x8e584c3d) (B 0x49403d34 59 (B 0x43 71 D (P 0x64)) (P 0x4c43)))]

theorem checkHp1_m27_29_119 : checkKAll (-27) (121) 29 119 (Nat.land 0x800808105224840a00100120000000 (rangeMask 29 119)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_29_119 = true := by rfl

def hp0Cert_m27_29 : List (List CertTree) := [hp1Cert_m27_29_84,hp1Cert_m27_29_86,hp1Cert_m27_29_92,hp1Cert_m27_29_99,hp1Cert_m27_29_107,hp1Cert_m27_29_119]

theorem checkHp0_m27_29 : checkHp0Cert (-27) 0x800808105224840a00100120000000 29 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [32,44,57,59,66,71,74,77,81,84,86,92,99,107,119] hp0Cert_m27_29 = true := by
  unfold hp0Cert_m27_29
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_29_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_29_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_29_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_29_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_29_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_29_119 ?_
  rfl

def hp1Cert_m27_32_84 : List CertTree :=
[(B 0x6b5b58544c4b4843423f3d3c3a373634 66 (P 0x39) (K 0)),(P 0x5855514f4c4b),(P 0x5d5b5955504f4e4c4b423f3d3c3a36),(B 0x666160575652514d4b3f3c3a3736 44 D (B 0x484033 66 (P 0x39) (B 0 71 D (K 0)))),(B 0x62534b4a413f3c373630 74 (P 0x4031) (B 0x958f6360513d 71 (P 0x4e3433) (B 0x34 66 (P 0x39) (B 0 44 (X 0x33 (LeafCert.inLossNotExtra [2] [(47,[(-42,-1)])] [47] [[(2,1),(14,1),(35,1),(47,2),(54,1),(80,1),(87,1)]])) (K 0x4f33))))),(P 0x5451)]

theorem checkHp1_m27_32_84 : checkKAll (-27) (89) 32 84 (Nat.land 0x800808105224840a00100120000000 (rangeMask 32 84)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_32_84 = true := by rfl

def hp1Cert_m27_32_86 : List CertTree :=
[(P 0x6866595552514b4a46413f3c3837)]

theorem checkHp1_m27_32_86 : checkKAll (-27) (91) 32 86 (Nat.land 0x800808105224840a00100120000000 (rangeMask 32 86)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 86)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 86)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_32_86 = true := by rfl

def hp1Cert_m27_32_92 : List CertTree :=
[(B 0x443f3c3b3732302d28 81 (P 0x392a) (B 0x574b36 74 (B 0x6160525131 66 (P 0x4039) (P 0x746a6548)) (P 0x746560535131))),(B 0x5c53443c3b37 84 (P 0x625752514b463f36) D)]

theorem checkHp1_m27_32_92 : checkKAll (-27) (97) 32 92 (Nat.land 0x800808105224840a00100120000000 (rangeMask 32 92)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_32_92 = true := by rfl

def hp1Cert_m27_32_99 : List CertTree :=
[(P 0x4b),(P 0x4b49),(P 0x4e4c4b45),(P 0x54534c4b4a4542),(P 0x584c4b4645423c),(P 0x514c494845),(P 0x5d5755524c4b4a464542413c37),(B 0x53443c3b373130 66 (P 0x8c7d696650) (P 0x665650))]

theorem checkHp1_m27_32_99 : checkKAll (-27) (104) 32 99 (Nat.land 0x800808105224840a00100120000000 (rangeMask 32 99)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_32_99 = true := by rfl

def hp1Cert_m27_32_107 : List CertTree :=
[(B 0x47433c35342d2c2823221e 84 (B 0xa04844423f27 81 D (B 0x574b36 77 (P 0x2e) (B 0x8854 92 (P 0x401f) (B 0x1f 74 D (B 0x3d 66 (P 0x32) (B 0 86 (P 0x25) (K 0))))))) D),(B 0x6b443f3c36352d2c2b28 66 (P 0x565448413a32) (B 0x8b66605348 71 (P 0x3734) (B 0x34 77 (P 0x2e) (B 0x3d 81 D (B 0x41 74 (X 0x3a (LeafCert.inLossNotExtra [2] [(77,[(-72,-1)])] [77] [[(2,1),(35,1),(44,1),(54,1),(77,2),(87,1),(110,1)]])) (K 0x3a31)))))),(B 0x6b45443c3a3735 71 (P 0x43) (P 0x5855524f4b46)),(B 0x453c352d2c2b2823 77 (P 0x9a8b645f532e) (B 0x43362e 84 (P 0x574c4844403f27) D)),(B 0x47443c373531302d2c28 44 D (B 0x453a2b 71 (P 0x4e43) (B 0x6043 77 (P 0x4c4b3d) (B 0x4c3d 84 (P 0x36) (P 0x65)))))]

theorem checkHp1_m27_32_107 : checkKAll (-27) (112) 32 107 (Nat.land 0x800808105224840a00100120000000 (rangeMask 32 107)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_32_107 = true := by rfl

def hp1Cert_m27_32_119 : List CertTree :=
[(B 0x43403c3b383735342e2d2b282725201f1e 86 (P 0x645752) (P 0x6431)),(P 0x483b3837),(P 0x473c3837),(B 0x524b4a3c3b38 84 (P 0x3633) D),(B 0x4b3c3b37312e2d2928 44 D (P 0x594c45423833)),(B 0x4b433c3b3835342e2d2b282725201f1e 71 (P 0x37) (B 0x4037 57 (P 0x29) (P 0x5856)))]

theorem checkHp1_m27_32_119 : checkKAll (-27) (124) 32 119 (Nat.land 0x800808105224840a00100120000000 (rangeMask 32 119)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 119)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 119)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_32_119 = true := by rfl

def hp0Cert_m27_32 : List (List CertTree) := [hp1Cert_m27_32_84,hp1Cert_m27_32_86,hp1Cert_m27_32_92,hp1Cert_m27_32_99,hp1Cert_m27_32_107,hp1Cert_m27_32_119]

theorem checkHp0_m27_32 : checkHp0Cert (-27) 0x800808105224840a00100120000000 32 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [44,57,59,66,71,74,77,81,84,86,92,99,107,119] hp0Cert_m27_32 = true := by
  unfold hp0Cert_m27_32
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_32_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_32_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_32_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_32_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_32_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_32_119 ?_
  rfl

def hp1Cert_m27_44_84 : List CertTree :=
[(P 0x948f8e8b7c686563615c5352513f3d3a),(P 0x5f5b554f4c4948),(B 0x618f88856b6662605c564d443f3d3a 59 (P 0x4c42) (P 0x514c42)),(B 0x69534a484341403f 59 (P 0x8b7c636257) (B 0x578b77635b42 66 (P 0x45) (B 0x49 74 (P 0x3d) (X 0 (LeafCert.inLossNotExtra [14] [(47,[(-37,1)])] [47] [[(14,1),(47,2),(54,1),(80,1),(87,1)]]))))),(B 0x8f5a4b46454342403f 66 (P 0x504f) (B 0x54 59 (P 0x4f4c49) (B 0x5f57 74 (B 0x666056 77 (X 0 LeafCert.inExtraK0) (P 0x49)) (B 0x66604f 77 (P 0x49) (X 0 LeafCert.inExtraK0)))))]

theorem checkHp1_m27_44_84 : checkKAll (-27) (101) 44 84 (Nat.land 0x800808105224840a00100120000000 (rangeMask 44 84)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_44_84 = true := by rfl

def hp1Cert_m27_44_86 : List CertTree :=
[(B 0x6b55524a4643 81 (B 0x5b48 74 D (B 0x66 66 D (B 0 77 (P 0x49) (X 0 LeafCert.inExtraK0)))) (P 0x45))]

theorem checkHp1_m27_44_86 : checkKAll (-27) (103) 44 86 (Nat.land 0x800808105224840a00100120000000 (rangeMask 44 86)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_44_86 = true := by rfl

def hp1Cert_m27_44_92 : List CertTree :=
[(B 0x684443403b393734 81 (B 0x5a484536 66 D (B 0x5450 74 (P 0x664f) (B 0x4f 59 D (B 0 77 D (X 0 LeafCert.inExtraK0))))) (B 0x48 66 (P 0x69575453504f4541) (B 0x5753504f45 74 (P 0x866a60583d) (B 0x653d 59 (B 0x42 77 (X 0x4c3a LeafCert.inExtraK0) (X 0x4c3a LeafCert.inExtraK0)) (P 0x6342))))),(B 0x5251464443 84 (B 0x6b5542 66 (P 0x6a5350) (B 0x5350 81 (B 0x48 74 D (B 0 77 D (X 0 LeafCert.inExtraK0))) (P 0x45))) D)]

theorem checkHp1_m27_44_92 : checkKAll (-27) (109) 44 92 (Nat.land 0x800808105224840a00100120000000 (rangeMask 44 92)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_44_92 = true := by rfl

def hp1Cert_m27_44_99 : List CertTree :=
[(P 0x4d4a4846433b39383634),(B 0x605c43403934 81 (P 0x84807069635a4f4845) (B 0x846563453d33 74 (P 0x52493f3a) (B 0x8e7f6766615b3a 66 D (B 0 77 D (K 0))))),(P 0x80675f5a544a),(P 0x888668524d3f3d),(P 0x625f5a544a),(B 0x80695a484645393634 57 (P 0x524f4a4340) (B 0x6388877e615d40 59 (B 0 66 (B 0 74 D (B 0 77 (P 0x49) (X 0 LeafCert.inExtraK0))) (P 0x66)) (P 0x58))),(B 0x63605c4340393634 74 (B 0x9d8f8b80756561565244 66 (P 0x50) (B 0x51 77 (P 0x37) (B 0 81 (P 0x33) (X 0 LeafCert.inExtraK0)))) (P 0x676665615857544945423f3a)),(B 0x9a926463605d5c59554a434039383634 81 (P 0x33) (P 0x4b)),(B 0x5344433d3b 74 (P 0x514c) (B 0x514c 66 (B 0x6950 59 (P 0x746756) (B 0x7f66 84 D (P 0x48))) (P 0x66605650)))]

theorem checkHp1_m27_44_99 : checkKAll (-27) (116) 44 99 (Nat.land 0x800808105224840a00100120000000 (rangeMask 44 99)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_44_99 = true := by rfl

def hp1Cert_m27_44_107 : List CertTree :=
[(B 0x4f48474340393534312e2c 84 (P 0x639581684433) D),(B 0x474443 84 (B 0x83816842 81 D (P 0x45)) D),(B 0x766f6b5c5644403b35332e2c 81 (B 0x5448 59 D (B 0 74 (B 0x6660 77 (X 0 LeafCert.inExtraK0) (P 0x49)) (B 0x6660 77 (P 0x49) (X 0 LeafCert.inExtraK0)))) (B 0x604f484541 74 (P 0x51) (B 0x65 77 D (B 0x3d 59 (X 0x42 LeafCert.inExtraK0) (K 0x42))))),(B 0x5d474339352e2c2b 84 (B 0x826b52423b332a 81 (B 0x5b48 74 D (B 0x66 66 D (B 0 77 (P 0x49) (X 0 LeafCert.inExtraK0)))) (P 0x45)) D),(B 0x47433935342e2c 84 (B 0x6848444233 66 (P 0x32) (P 0x636053)) D),(B 0x484744433d39363534 57 (P 0x4d4938) (B 0 86 (P 0x5d5552) (B 0x40 74 (B 0x57514f 59 D (B 0 66 (B 0 77 (B 0 81 (P 0x45) (B 0 84 (P 0x42) (B 0 92 D (K 0)))) (P 0x49)) (P 0x41))) (B 0x886051 81 (B 0x5745 66 (B 0 59 (B 0 77 D (B 0 84 (B 0 92 (X 0 LeafCert.inExtraK0) (P 0x3a)) (P 0x42))) (P 0x66)) (P 0x41)) (P 0x625745)))))]

theorem checkHp1_m27_44_107 : checkKAll (-27) (124) 44 107 (Nat.land 0x800808105224840a00100120000000 (rangeMask 44 107)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_44_107 = true := by rfl

def hp1Cert_m27_44_119 : List CertTree :=
[(B 0x875c544744403938353433312c2a 59 (P 0x2b) (P 0x7d6543)),(B 0x4f403b3938353433312e 74 (P 0x7667669460523a) (P 0x8e61523a)),(P 0x54534f4a433b3a3938),(P 0x58524f4c4a48433b),(P 0x4948464340),(P 0x4743),(P 0x4948464340),(B 0x4f48433b3a393834 66 (B 0x60575335 74 (P 0x3d) (B 0 77 (B 0 81 (P 0x44) (B 0 84 (P 0x42) (B 0 86 (K 0) (P 0x40)))) (P 0x54))) (P 0x5635)),(B 0x4442 59 (P 0x4c49) (P 0x4c4943))]

theorem checkHp1_m27_44_119 : checkKAll (-27) (136) 44 119 (Nat.land 0x800808105224840a00100120000000 (rangeMask 44 119)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_44_119 = true := by rfl

def hp0Cert_m27_44 : List (List CertTree) := [hp1Cert_m27_44_84,hp1Cert_m27_44_86,hp1Cert_m27_44_92,hp1Cert_m27_44_99,hp1Cert_m27_44_107,hp1Cert_m27_44_119]

theorem checkHp0_m27_44 : checkHp0Cert (-27) 0x800808105224840a00100120000000 44 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [57,59,66,71,74,77,81,84,86,92,99,107,119] hp0Cert_m27_44 = true := by
  unfold hp0Cert_m27_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_44_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_44_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_44_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_44_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_44_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_44_119 ?_
  rfl

def hp0Cert_m27_57 : List (List CertTree) :=
[[],[],[(P 0x514d332e)],[(P 0x4d),(B 0x534d474341403d38 99 (P 0x746b4a) D),(P 0x534d4a474544434038),(P 0x615b4a),(P 0x58544c49474443),(P 0x746b554f4d4b4947),(P 0x514d4c494744434240),(B 0x5c4d444038353431 99 (P 0x5888786443956b61605d) D)]]

theorem checkHp0_m27_57 : checkHp0Cert (-27) 0x800808105224840a00100120000000 57 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [59,66,71,74,77,81,84,86,92,99,107,119] hp0Cert_m27_57 = true := by rfl

def hp1Cert_m27_59_84 : List CertTree :=
[(P 0x66635f5651504a),(P 0x595550),(B 0x8071706b616056524d48433f 66 (P 0x41) (P 0x655b53514442)),(B 0x6a8374716b69625f5a534a 71 (P 0x4e) (P 0x5b4f)),(B 0x6b685c3936 71 (P 0x474645423f3c) (B 0x6559 77 (B 0x6957564f4b46 66 D (P 0x635f)) (B 0x70695a534f4846 66 D (B 0x58 74 D (X 0 LeafCert.inExtraK0)))))]

theorem checkHp1_m27_59_84 : checkKAll (-27) (116) 59 84 (Nat.land 0x800808105224840a00100120000000 (rangeMask 59 84)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_59_84 = true := by rfl

def hp1Cert_m27_59_92 : List CertTree :=
[(B 0x69665956433b3935 84 (P 0x6a535133) D),(B 0x5352484443 71 (P 0x5b46) (B 0x684f 81 (B 0x5754 74 D (B 0 77 D (X 0 LeafCert.inExtraK0))) (B 0x5750 74 (B 0x866560 77 D (X 0x49 LeafCert.inExtraK0)) (B 0x6551 77 (X 0x4c49 LeafCert.inExtraK0) (X 0x544c49 LeafCert.inExtraK0)))))]

theorem checkHp1_m27_59_92 : checkKAll (-27) (124) 59 92 (Nat.land 0x800808105224840a00100120000000 (rangeMask 59 92)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 92)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 92)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_59_92 = true := by rfl

def hp1Cert_m27_59_99 : List CertTree :=
[(B 0x605943393734322e 71 (P 0x474030) (B 0x484030 81 (B 0x92717069635750 77 (B 0x544f41 74 (P 0x44) (B 0 84 (K 0) (P 0x33))) (P 0x36)) (B 0x676680695045 77 (P 0x36) (B 0x534941 84 (P 0x3a) (B 0x65635442 74 D (K 0)))))),(B 0x746f6b646059554e47433c3934 66 (P 0x4c4937) (P 0x654c4940)),(B 0x6665588f8180676361605d525143423f3934 66 (P 0x5444) (B 0x5b44 77 D (B 0x49 81 D (K 0)))),(P 0x535246454341),(P 0x535246454341),(B 0x65958f816761605d5251433f3934 66 (P 0x96635344) (B 0x9a6344 77 D (P 0x4c49))),(B 0x605d433934322e 81 (P 0x5f5756504c41) (B 0x928f7d7069665f50 71 (P 0x403c37) (B 0x3730 77 (P 0x36) (B 0x8e8462 74 D (B 0x63423a 84 (P 0x33) (K 0x3d))))))]

theorem checkHp1_m27_59_99 : checkKAll (-27) (131) 59 99 (Nat.land 0x800808105224840a00100120000000 (rangeMask 59 99)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_59_99 = true := by rfl

def hp1Cert_m27_59_107 : List CertTree :=
[(B 0x5248474443 99 (P 0x66564f4542) (B 0x42 84 (B 0x51 81 (P 0x54534f) (P 0x68665654)) D)),(B 0x71676360575248474340 77 (P 0x4c493d) (P 0x6a4c493d)),(B 0x886152484743 74 D (P 0x58515049)),(B 0x6957524543 84 (B 0x51 74 D (X 0 LeafCert.inExtraK0)) D),(B 0x66565452504f484443 74 (X 0x514c LeafCert.inExtraK0) (P 0x63514c)),(B 0x78666356524f48474340 84 (B 0x6a655142 77 D (B 0 81 D (X 0 LeafCert.inExtraK0))) D),(B 0x6057524f4847454443 77 (P 0x4c) (P 0x624c))]

theorem checkHp1_m27_59_107 : checkKAll (-27) (139) 59 107 (Nat.land 0x800808105224840a00100120000000 (rangeMask 59 107)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 107)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 107)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_59_107 = true := by rfl

def hp1Cert_m27_59_119 : List CertTree :=
[(B 0x4a48433b3938 107 (P 0x514c) (B 0x53504c41 77 (P 0x5140) (P 0x635f))),(B 0x64626058534c4a494443423a3835 74 D (P 0x5534)),(P 0x76676258534c499d604a4443423d3835),(P 0x544c4b4a49444342),(P 0x56534d4c494342),(P 0x3d3a3835)]

theorem checkHp1_m27_59_119 : checkKAll (-27) (151) 59 119 (Nat.land 0x800808105224840a00100120000000 (rangeMask 59 119)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (-27))))) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) hp1Cert_m27_59_119 = true := by rfl

def hp0Cert_m27_59 : List (List CertTree) := [hp1Cert_m27_59_84,hp1Cert_m27_59_92,hp1Cert_m27_59_99,hp1Cert_m27_59_107,hp1Cert_m27_59_119]

theorem checkHp0_m27_59 : checkHp0Cert (-27) 0x800808105224840a00100120000000 59 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [66,71,74,77,81,84,86,92,99,107,119] hp0Cert_m27_59 = true := by
  unfold hp0Cert_m27_59
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_59_84 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_59_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_59_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_59_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m27_59_119 ?_
  rfl

def hp0Cert_m27_66 : List (List CertTree) :=
[[(P 0x62),(P 0x63)],[(P 0x6a66594544)],[(P 0x6f6b5d473c3b),(P 0x7c67656362615f5a595654504c4b4a424140),(P 0x806763615f5a5956544c4b4a424140),(P 0x6a65605942403f3b),(B 0x5d5c59555350434140 84 (P 0x6d6b) D)],[(P 0x473c393534),(B 0x4a4439373534 81 (P 0x92848075716968615a5950) (B 0x69685048 77 (B 0x65635f5a59544c494136 84 (P 0x3a) (B 0 86 D (X 0 LeafCert.inExtraK0))) (P 0x62595754534c494136))),(B 0x716a605a59514f4c4a49444241403937 81 (P 0x48) (P 0x575450)),(P 0x5d5c5957),(B 0x69664a39373534 86 (P 0x38) (B 0x595640 74 (B 0x8f4f33 84 (B 0x6386846a656042 77 (P 0x36) (B 0 81 (K 0) (P 0x3a))) (P 0x4442)) (B 0x6763514f494233 81 (P 0x846a625748) (B 0x926a5750 77 D (B 0x41 84 (P 0x3a) (K 0))))))],[(B 0x5d544e4745443d3c32 77 (P 0x5f4f4a37) (B 0x7d645f4a 84 (B 0x56 99 (P 0x51) (P 0x60)) (P 0x6856))),(B 0x6157514a 84 (B 0x6660 77 (P 0x4f4c) (B 0x534c 81 (P 0x63) (P 0x62))) D),(P 0x5f5a5554423d3a),(P 0x676665635f5a59585653504a4744413b),(B 0x6642413e 74 (P 0x636160) (B 0x60 81 (P 0x5b59) (P 0x655b))),(B 0x816b5f59544744 74 (P 0x4841) D),(P 0x676665635f5a59585653504a4744413b),(B 0x6057514a 77 (P 0x544f4c) (B 0x594f4c 81 (B 0x62 84 (B 0 86 (P 0x55) (B 0 92 (X 0 LeafCert.inExtraK0) (P 0x50))) (P 0x53)) (P 0x62)))],[(P 0x5350),(B 0x6157524f4a4843 107 D (P 0x62595041)),(P 0x4b4a43),(P 0x56504f4c4a)]]

theorem checkHp0_m27_66 : checkHp0Cert (-27) 0x800808105224840a00100120000000 66 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [71,74,77,81,84,86,92,99,107,119] hp0Cert_m27_66 = true := by rfl

def hp0Cert_m27_71 : List (List CertTree) :=
[[(B 0x7f7572686463605d5c575654524e4d49484746454443423f3c 77 (P 0x36) (P 0x3a37)),(P 0x4a474543423f3c37),(B 0x8265646362605d5c595857544e49484746454443423f3c39 77 (X 0x37 LeafCert.inExtraK0) (P 0x4b36))],[(P 0x9c826864635d594e473f3e3c)],[(B 0x7d766b6a6968665d4e4d3c32 84 (P 0x423f36) D),(P 0x524e4b494640),(P 0x49464340)],[(B 0x6b68514e3c3934 77 (B 0x62786665635754524b36 86 D (P 0x5540)) (B 0x4836 84 (P 0x8866635957545247) (B 0x66595752 86 (P 0x3f3d) (P 0x8884656462585554463d)))),(P 0x85807e766b686563605a514e4b49403c39),(P 0x615b595857555351423c),(P 0x3f),(P 0x3f),(P 0x8b887e787674736b696866605a514e483c39)],[(B 0x5d4e4744413c3a35 81 (P 0x38) (B 0x8576695f50 77 (P 0x3734) (B 0x8e4f4c34 86 D (P 0x5546)))),(B 0x5d4e473d3c 81 (P 0x53503b) (B 0x615a504b4941 86 (P 0x524f) (P 0x7c756a6455))),(P 0x5d5c5b)],[(P 0x5853),(B 0x70695a4e4c4b4a433c3a38 86 D (P 0x6a65585246)),(P 0x574e4c4a4644433c),(P 0x4d4c46),(P 0x49464443)]]

theorem checkHp0_m27_71 : checkHp0Cert (-27) 0x800808105224840a00100120000000 71 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [74,77,81,84,86,92,99,107,119] hp0Cert_m27_71 = true := by rfl

def hp0Cert_m27_74 : List (List CertTree) :=
[[(P 0x5f47464544434241403f),(P 0x5f464543413f39)],[(P 0x989793918e8c8b83817f75676665646361605d59575552514d47433e)],[(B 0x85665a573f 81 (P 0x4b4441) (P 0x887f7c736a6867656361565450)),(P 0x63615a595654504f4948),(P 0x636261605f5b58575352),(P 0x85837f7667666463605d5c5956554a4943)],[(B 0x573937 86 (P 0x5955514f43403f) (B 0x628e7f7872706a6968665d5a524b403f 84 (P 0x42) (B 0x56 92 D (B 0x3d 81 D (K 0))))),(P 0x6362615f5a595150413b),(B 0x66806b61605c524847423e 81 (P 0x44) (P 0x6a6763625b5351)),(P 0x594a4140),(P 0x6663615f565150453b)],[(B 0x615a54524f3735 86 D (B 0 92 D (B 0 99 (P 0x51) (B 0 84 (B 0x6656 81 (X 0 LeafCert.inExtraK0) (P 0x50)) D)))),(P 0x66615654524847),(B 0x666160575652515048 92 (P 0x4c49) (B 0x4c49 86 (P 0x46) (X 0 (LeafCert.inLossNotExtra [44] [(77,[(-20,-1)])] [77] [[(44,1),(54,1),(77,2),(87,1),(110,1)]])))),(P 0x62615752)],[(P 0x665f5a594a44433f3d),(P 0x57),(P 0x5653524d)]]

theorem checkHp0_m27_74 : checkHp0Cert (-27) 0x800808105224840a00100120000000 74 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [77,81,84,86,92,99,107,119] hp0Cert_m27_74 = true := by rfl

def hp0Cert_m27_77 : List (List CertTree) :=
[[(P 0x5046)],[(P 0x47433b37)],[(B 0x678378747269615a59575042 84 (P 0x473e) D),(P 0x62615f5b5a58555445),(P 0x4f4b4a49464342)],[(P 0x8375726d6b676661605f5c5a5753514945444240),(B 0x8866605d5c585755544c41403f 84 D (P 0x615a)),(B 0x7a646361605b5a58565351504c4945444240 86 (P 0x3f) (K 0))],[(B 0x696861594f4b4742 92 (P 0x504c) (P 0x57504c)),(P 0x726b66615c5a5654504f4b49)],[(P 0x67645c5a54524c4b4a),(P 0x5b5a5855544c4b4a)]]

theorem checkHp0_m27_77 : checkHp0Cert (-27) 0x800808105224840a00100120000000 77 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [81,84,86,92,99,107,119] hp0Cert_m27_77 = true := by rfl

def hp0Cert_m27_81 : List (List CertTree) :=
[[],[(X 0x6845443e3d3b LeafCert.inExtraK0)],[(B 0x6842413e 86 (X 0x6764 LeafCert.inExtraK0) (X 0x6564 LeafCert.inExtraK0))],[(P 0x656260),(P 0x636260)],[(B 0x806968665956535046444140 99 D (B 0x62 92 D (B 0x5b 86 (X 0x55 LeafCert.inExtraK0) (X 0x55 LeafCert.inExtraK0)))),(P 0x68564b47),(P 0x65626059514f)],[(P 0x5f5c58),(P 0x65615954524f4c4a)]]

theorem checkHp0_m27_81 : checkHp0Cert (-27) 0x800808105224840a00100120000000 81 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [84,86,92,99,107,119] hp0Cert_m27_81 = true := by rfl

def hp0Cert_m27_84 : List (List CertTree) :=
[[],[(P 0x6841403f3e)],[(P 0x54535251504c49484745)],[(P 0x685f5d5b)],[(P 0x6766625d5c59514f),(P 0x545352504f4a)]]

theorem checkHp0_m27_84 : checkHp0Cert (-27) 0x800808105224840a00100120000000 84 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [86,92,99,107,119] hp0Cert_m27_84 = true := by rfl

def hp0Cert_m27_86 : List (List CertTree) :=
[[(P 0x666450)],[(P 0x645f4c4b47),(P 0x62605f)],[]]

theorem checkHp0_m27_86 : checkHp0Cert (-27) 0x800808105224840a00100120000000 86 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [92,99,107,119] hp0Cert_m27_86 = true := by rfl

def hp0Cert_m27_92 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m27_92 : checkHp0Cert (-27) 0x800808105224840a00100120000000 92 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [99,107,119] hp0Cert_m27_92 = true := by rfl

def hp0Cert_m27_99 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m27_99 : checkHp0Cert (-27) 0x800808105224840a00100120000000 99 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [107,119] hp0Cert_m27_99 = true := by rfl

def hp0Cert_m27_107 : List (List CertTree) :=
[]

theorem checkHp0_m27_107 : checkHp0Cert (-27) 0x800808105224840a00100120000000 107 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [119] hp0Cert_m27_107 = true := by rfl

def hp0Cert_m27_119 : List (List CertTree) :=
[]

theorem checkHp0_m27_119 : checkHp0Cert (-27) 0x800808105224840a00100120000000 119 (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) [] hp0Cert_m27_119 = true := by rfl

def treeCert_m27 : List (List (List CertTree)) := [hp0Cert_m27_29,hp0Cert_m27_32,hp0Cert_m27_44,hp0Cert_m27_57,hp0Cert_m27_59,hp0Cert_m27_66,hp0Cert_m27_71,hp0Cert_m27_74,hp0Cert_m27_77,hp0Cert_m27_81,hp0Cert_m27_84,hp0Cert_m27_86,hp0Cert_m27_92,hp0Cert_m27_99,hp0Cert_m27_107,hp0Cert_m27_119]

theorem checkTree_m27 : checkForSCert (-27) (inExtraK0 (-27)) (inExtra (-27)) (inLoss (-27)) treeCert_m27 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-27 : Int))) = 0x800808105224840a00100120000000 := by rfl
  have hA : (Nat.land 0x800808105224840a00100120000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x800808105224840a00100120000000 = [29,32,44,57,59,66,71,74,77,81,84,86,92,99,107,119] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m27
  refine checkForSCertLoop_cons checkHp0_m27_29 ?_
  refine checkForSCertLoop_cons checkHp0_m27_32 ?_
  refine checkForSCertLoop_cons checkHp0_m27_44 ?_
  refine checkForSCertLoop_cons checkHp0_m27_57 ?_
  refine checkForSCertLoop_cons checkHp0_m27_59 ?_
  refine checkForSCertLoop_cons checkHp0_m27_66 ?_
  refine checkForSCertLoop_cons checkHp0_m27_71 ?_
  refine checkForSCertLoop_cons checkHp0_m27_74 ?_
  refine checkForSCertLoop_cons checkHp0_m27_77 ?_
  refine checkForSCertLoop_cons checkHp0_m27_81 ?_
  refine checkForSCertLoop_cons checkHp0_m27_84 ?_
  refine checkForSCertLoop_cons checkHp0_m27_86 ?_
  refine checkForSCertLoop_cons checkHp0_m27_92 ?_
  refine checkForSCertLoop_cons checkHp0_m27_99 ?_
  refine checkForSCertLoop_cons checkHp0_m27_107 ?_
  refine checkForSCertLoop_cons checkHp0_m27_119 ?_
  rfl

def hp1Cert_m25_30_42 : List CertTree :=
[]

theorem checkHp1_m25_30_42 : checkKAll (-25) (47) 30 42 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 42)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_42 = true := by rfl

def hp1Cert_m25_30_51 : List CertTree :=
[(P 0x5a575452)]

theorem checkHp1_m25_30_51 : checkKAll (-25) (56) 30 51 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 51)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 51)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 51)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_51 = true := by rfl

def hp1Cert_m25_30_54 : List CertTree :=
[(P 0x635e5d5b5854524f)]

theorem checkHp1_m25_30_54 : checkKAll (-25) (59) 30 54 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 54)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_54 = true := by rfl

def hp1Cert_m25_30_57 : List CertTree :=
[(P 0x635d5b5a),(P 0x6967645b55524f)]

theorem checkHp1_m25_30_57 : checkKAll (-25) (62) 30 57 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 57)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_57 = true := by rfl

def hp1Cert_m25_30_60 : List CertTree :=
[(P 0x69635e5d5a),(P 0x5e),(P 0x696766646155524f4c)]

theorem checkHp1_m25_30_60 : checkKAll (-25) (65) 30 60 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 60)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_60 = true := by rfl

def hp1Cert_m25_30_72 : List CertTree :=
[(P 0x6a6764615e5b524c46),(P 0x6764615e5b58524c),(P 0x64615b58524c),(P 0x6764615e58524c)]

theorem checkHp1_m25_30_72 : checkKAll (-25) (77) 30 72 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 72)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_72 = true := by rfl

def hp1Cert_m25_30_84 : List CertTree :=
[(B 0x726c64615e5b58524f4c3d3a37363431 57 (P 0x5d) (B 0 42 (B 0 54 (B 0x4e 60 (P 0x45) (P 0x3f)) (P 0x544e)) (B 0 72 (P 0x33) (B 0 51 (B 0x4b3c 54 (B 0 60 (P 0x45) (P 0x3f)) (P 0x4e)) (P 0x5d3c))))),(B 0x5e5b58524f4c3d3a373634 57 (P 0x4e42) (B 0x6742 60 (P 0x69574b) (B 0x6a644b 51 (B 0x3c 54 D (X 0 LeafCert.inExtraK0)) (P 0x5d3c)))),(B 0x69615e5b524f4c4b3d 42 (P 0x514e) (P 0x48)),(P 0x945e5d524f4e4c48),(P 0x947c615e54524f4c48),(B 0x5e5b58524c3d3a373634 51 (P 0x483c) (B 0x61543c 60 (B 0x6957 54 (P 0x3f) (P 0x45)) (P 0x694b)))]

theorem checkHp1_m25_30_84 : checkKAll (-25) (89) 30 84 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 84)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 84)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_84 = true := by rfl

def hp1Cert_m25_30_96 : List CertTree :=
[(P 0x524f4e4b),(B 0x5b915e58524f4c43403d3a393634 51 D (P 0x643c)),(B 0x43403d 42 (P 0x5b524f4c) (B 0x48 60 (B 0x4b9487694c 72 (P 0x66) (P 0x6a66)) D)),(B 0x69665a48 42 (P 0x5e57) (B 0 54 (P 0x5d) (K 0x876a63))),(B 0x5b915e58524f4c403d3a393634 51 D (P 0x643c))]

theorem checkHp1_m25_30_96 : checkKAll (-25) (101) 30 96 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 96)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_96 = true := by rfl

def hp1Cert_m25_30_99 : List CertTree :=
[(B 0x615855524f4c49433d393731 51 D (P 0x645e3c)),(B 0x4f494843 51 (P 0x4b) (P 0x524b)),(B 0x61524f4b48433d 57 (B 0 72 (P 0x5142) (B 0x42 54 (P 0x3f) (B 0 60 (P 0x45) (X 0 LeafCert.inExtraK0)))) (P 0x57)),(P 0x514f494843),(P 0x4e4948),(P 0x514f494843),(B 0x5b58524f4c49483d3937 60 (B 0x6c45 54 (P 0x3f) (P 0x4e)) (P 0x6c5e45)),(B 0x524c4943403d3c 51 (B 0x4b 60 D (P 0x5d5a)) (P 0x614f4b))]

theorem checkHp1_m25_30_99 : checkKAll (-25) (104) 30 99 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 99)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_99 = true := by rfl

def t_m25_30_102_0 : CertTree := (B 0x5b55524f4c4946433d3734312e2824221f 42 (P 0x2a21) (B 0 57 (P 0x42a37f6a6139) (B 0 51 (B 0x614b332d2a 84 (P 0x5442) (P 0x5e30)) (B 0x61 54 (B 0x36 84 (B 0x6c5e30 60 (P 0x63544e2d) (P 0x9d644e45)) (P 0x6c645e4e453027)) (P 0x6a66645e4e362d)))))
theorem ct_m25_30_102_0 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 39 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_102_0 = true := by rfl
def t_m25_30_102_1 : CertTree := (B 0x37342e2822 54 (B 0 57 (B 0x4339 84 (P 0x5d5b5a55524f4c463d3a3027) (P 0x4e4c45423f3c3a363027)) (B 0xaca3554f4e434239 51 (P 0x3d3c) (B 0x3c 84 (B 0x4c3a27 60 (B 0x45 72 (P 0x52514b463f) (P 0x4b463f33)) (B 0x45 72 (P 0x5d514b463f) (P 0x5751463f33))) (B 0x948d583a27 60 (B 0x6957 72 (P 0x4633) (P 0x5233)) (P 0x6457))))) (P 0x7c6a6967615e58524c9f9c554f49464340362d))
theorem ct_m25_30_102_1 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 42 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_102_1 = true := by rfl
def t_m25_30_102_2 : CertTree := (B 0x694945423f3d3a3734 54 (P 0x5b5a55434036) (P 0x5e5a55544e36))
theorem ct_m25_30_102_2 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_102_2 = true := by rfl
def t_m25_30_102_3 : CertTree := (B 0x947c665e5b55524f4e4c4643403d3a37342e 57 (P 0x30) (B 0 60 (B 0 72 (P 0x4b) (P 0x33)) (B 0 72 (P 0x33) (X 0 LeafCert.inExtraK0))))
theorem ct_m25_30_102_3 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_102_3 = true := by rfl
def t_m25_30_102_4 : CertTree := (P 0x55514f4b49484543423d3c3a39373634)
theorem ct_m25_30_102_4 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_102_4 = true := by rfl
def t_m25_30_102_5 : CertTree := (P 0x57524b4948464543423f3d3c3a373634)
theorem ct_m25_30_102_5 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_102_5 = true := by rfl
def t_m25_30_102_6 : CertTree := (P 0x52514b49484645433f3d3c3a373634)
theorem ct_m25_30_102_6 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_102_6 = true := by rfl
def t_m25_30_102_7 : CertTree := (B 0x4f493a37342e28 51 (P 0x4c4845423f3d332a) (B 0x615b3d 57 (P 0x524c4846433f3c3930) (B 0x483c30 54 (B 0x5e524c4640 60 (P 0x645d45) (B 0 72 (P 0x574b4533) (P 0x4b453f33))) (B 0x2d 72 (B 0x58 60 (P 0x514c4b463f33) (P 0x64635d5233)) (B 0x5851 60 (K 0x5746453f33) (P 0x4c4b453f33))))))
theorem ct_m25_30_102_7 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_102_7 = true := by rfl
def t_m25_30_102_8 : CertTree := (B 0x3c3330 39 (B 0xa35b55524f4c4946433d3431 42 (P 0x42) (B 0 51 (B 0 60 D (P 0x5a)) (P 0x4b))) (B 0x36 51 (B 0x694b453f3d 57 D (B 0x43 54 (B 0x5d 42 (B 0x4240 60 D (P 0x4c)) (P 0x34)) (P 0x4e))) (B 0x3d 57 (P 0x55514b4945433f) (B 0x554f4943 42 (B 0x34 84 (B 0x3f3a 54 (B 0 72 (B 0x58 60 (X 0x524c46 LeafCert.inExtraK0) (P 0x514c4b46)) (B 0x81645e51 60 (X 0 (LeafCert.neitherK0 [(21,[(-64,1),(-51,-1)])])) (P 0x4b))) (P 0x58524c4640)) (B 0x3f3a 72 (B 0x5e51 54 (P 0x40) (P 0x5845)) (P 0x7c5e51))) (B 0x4b453f3934 54 (P 0x635d40) (B 0x40 60 (B 0x4c 72 (P 0x46) (B 0 84 (P 0x3a) (X 0 LeafCert.inExtraK0))) (P 0x634c)))))))
theorem ct_m25_30_102_8 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_102_8 = true := by rfl
def t_m25_30_102_9 : CertTree := (B 0x4f4c4946433d3a372e2d2b2822 57 (P 0x706c6a67615e5b5552) (B 0 72 (P 0x706c6a67615e5b5552) (B 0 96 (B 0x523c33 51 D (B 0x61 60 (P 0x5a4b) (P 0x5b554b))) (B 0x5224 42 (P 0x615b513c3933) (P 0x5ea69d91695b39)))))
theorem ct_m25_30_102_9 : checkOneKTree (-25) (107) 30 102 0x49001001001248048040000000 0x40000000000000000040000000 0x20190c305860a4c908924224804 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_102_9 = true := by rfl
def hp1Cert_m25_30_102 : List CertTree := [t_m25_30_102_0,t_m25_30_102_1,t_m25_30_102_2,t_m25_30_102_3,t_m25_30_102_4,t_m25_30_102_5,t_m25_30_102_6,t_m25_30_102_7,t_m25_30_102_8,t_m25_30_102_9]

theorem checkHp1_m25_30_102 : checkKAll (-25) (107) 30 102 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 102)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_102 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 102)) = 0x49001001001248048040000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) = 0x40000000000000000040000000 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (-25))))) = 0x20190c305860a4c908924224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_30_102
  refine checkKAll_of_dirs (cs1 := [t_m25_30_102_6,t_m25_30_102_7,t_m25_30_102_8,t_m25_30_102_9]) (aBits := [39,42,51,54,57,60]) (bBits := [72,84,96,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_30_102_0 ?_; refine checkKDirList_cons_tree ct_m25_30_102_1 ?_; refine checkKDirList_cons_tree ct_m25_30_102_2 ?_; refine checkKDirList_cons_tree ct_m25_30_102_3 ?_; refine checkKDirList_cons_tree ct_m25_30_102_4 ?_; refine checkKDirList_cons_tree ct_m25_30_102_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_30_102_6 ?_; refine checkKDirList_cons_tree ct_m25_30_102_7 ?_; refine checkKDirList_cons_tree ct_m25_30_102_8 ?_; refine checkKDirList_cons_tree ct_m25_30_102_9 ?_; rfl

def hp1Cert_m25_30_105 : List CertTree :=
[(P 0x8a554c4946433f3d3c37),(B 0x49463d373431302d 39 D (B 0 60 (P 0x9d968d8a8755) (B 0x3c 51 (P 0x4b48) (P 0x8e69)))),(B 0x4c494643423d3734 39 D (P 0x6c885b)),(B 0x634f4943423d37 57 (P 0x39) (P 0x4e)),(P 0x524f4946433d),(B 0x4c494643423d3734 39 D (P 0x6c885b)),(B 0x4c4946433f3d3c37 54 D (B 0x45 60 (P 0x5a54) (P 0x5854))),(B 0x3d37 39 (B 0x554946433f 96 (B 0x36 72 (B 0x4e 54 D (P 0x54)) (P 0x5b58524e)) (P 0x4f4c3c36)) (B 0x463f 42 (B 0 96 (B 0x4c494336 54 (P 0x4b) (P 0x5b5245)) (B 0x3c36 54 (P 0x5d544b494542) (P 0x5b8d885e4f4945))) (P 0x57514948434239))),(B 0x46433d3a3734282522 51 (P 0x66645e5b5855524f4c492d) (B 0 54 (P 0x66615e5b5855524f4c492d) (B 0 84 (P 0x6664615e5b5855524f4c49) (B 0 99 (B 0x5249 39 (B 0x5533 72 (B 0x4e3f 57 D (P 0x48)) (P 0x644f4e)) (B 0x55 60 (P 0x4e4b453f3c) (B 0x45 72 (B 0x5b4e3f 57 D (P 0x48)) (P 0x634830ac6764615b583f)))) (B 0x493324 57 (P 0x4c42) (B 0 60 (P 0x5a42) (B 0 96 (P 0x9d97918761554b) (B 0x3c 39 (P 0x5b4c45423f36) (P 0x5e55453f36)))))))))]

theorem checkHp1_m25_30_105 : checkKAll (-25) (110) 30 105 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 105)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_105 = true := by rfl

def t_m25_30_117_0 : CertTree := (B 0x4643403d3a3734312e281f 57 (B 0x55524f4c 102 (P 0x5a2d24) (B 0x5b 99 (P 0x6463615e27) (B 0x3027 60 D (P 0x5a)))) (B 0 42 (B 0 72 (P 0x5b5855524e) (B 0 105 (B 0 99 (B 0x584f39 102 (P 0x524c302d) (B 0x422d 54 (P 0x36) (P 0x5b554e))) (B 0x584f3930 84 (P 0x756c5e48) (P 0x5b555248))) (P 0x4f4c49332a))) (B 0 105 (P 0x4f4c49332a) (B 0x21 51 (B 0x30 96 (P 0x524b3c33) (P 0x4e4b3c332a)) (B 0 96 (P 0x64614b3c332a) (B 0x52 72 (P 0x5b55514e42) (B 0 99 (B 0x4f483930 60 (P 0x5a573c) (P 0x5b5a554c3c)) (B 0xb24f30 60 (P 0x6c6a5e554c3c) (B 0x5e554c3c 84 (P 0x4b483f) (P 0x635b3f))))))))))
theorem ct_m25_30_117_0 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 39 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_117_0 = true := by rfl
def t_m25_30_117_1 : CertTree := (B 0x433d3a3734 99 (P 0x39) (B 0x49 54 (P 0x4f3f) (P 0x4f4c463f)))
theorem ct_m25_30_117_1 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 42 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_117_1 = true := by rfl
def t_m25_30_117_2 : CertTree := (P 0x46433d)
theorem ct_m25_30_117_2 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_117_2 = true := by rfl
def t_m25_30_117_3 : CertTree := (B 0x463d3734312e 42 (P 0x58554f4e43) (B 0x4f43 84 (P 0x8d8b84815e) (B 0 60 (B 0xa384695b4e3c 51 D (P 0x45)) D)))
theorem ct_m25_30_117_3 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_117_3 = true := by rfl
def t_m25_30_117_4 : CertTree := (P 0x6652463d3a39373431)
theorem ct_m25_30_117_4 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_117_4 = true := by rfl
def t_m25_30_117_5 : CertTree := (P 0x4e463d3c3a3734)
theorem ct_m25_30_117_5 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_117_5 = true := by rfl
def t_m25_30_117_6 : CertTree := (P 0x42)
theorem ct_m25_30_117_6 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_117_6 = true := by rfl
def t_m25_30_117_7 : CertTree := (B 0x856c5e5d463d3a37 42 D (P 0x8d58))
theorem ct_m25_30_117_7 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_117_7 = true := by rfl
def t_m25_30_117_8 : CertTree := (P 0x46433d)
theorem ct_m25_30_117_8 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_117_8 = true := by rfl
def t_m25_30_117_9 : CertTree := (B 0x463d3a37312e2b28 57 (P 0x5b4fa0965e5a55524c49) (B 0x30 42 (P 0x974f4c494339) (B 0x4f4c494339 84 (P 0x766c665e) (B 0x5e 60 (P 0x5b574e) (P 0x635b)))))
theorem ct_m25_30_117_9 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_117_9 = true := by rfl
def t_m25_30_117_10 : CertTree := (B 0x463d3a37342e2b28 42 (B 0x43 51 (B 0 57 (P 0x4c) (P 0x42)) (B 0 96 (P 0x3c) (B 0x33 99 (P 0x58524f4930) (B 0x30 60 (P 0x554c423c) (P 0x948d615b3c))))) (B 0x43 57 (B 0x52 99 (P 0x493930) (P 0x423930)) (B 0 99 (B 0x4f4930 72 (P 0x5a55524c) (B 0 54 (B 0x55 51 (P 0xb28d69643f2d) (B 0x36ac8d6442 84 (P 0x51) (P 0x3f))) (P 0x5a4c97552d))) (B 0x3027 84 (B 0x8d6c8a5e58 54 (P 0x45ac5536) (P 0x5554362d)) (B 0x5e 60 (P 0x693c) (B 0 54 (P 0x55544f4e453f) (B 0xa3554f45 72 (P 0x3c) (P 0x5b5a54))))))))
theorem ct_m25_30_117_10 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_117_10 = true := by rfl
def t_m25_30_117_11 : CertTree := (B 0x433d3a3734 99 (P 0x39) (B 0x49 54 (P 0x9a4f) (P 0x4f3f)))
theorem ct_m25_30_117_11 : checkOneKTree (-25) (122) 30 117 0x200249001001001248048040000000 0x200000000000000000000040000000 0x20180c325860a4c908924220000 105 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_117_11 = true := by rfl
def hp1Cert_m25_30_117 : List CertTree := [t_m25_30_117_0,t_m25_30_117_1,t_m25_30_117_2,t_m25_30_117_3,t_m25_30_117_4,t_m25_30_117_5,t_m25_30_117_6,t_m25_30_117_7,t_m25_30_117_8,t_m25_30_117_9,t_m25_30_117_10,t_m25_30_117_11]

theorem checkHp1_m25_30_117 : checkKAll (-25) (122) 30 117 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 117)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 117)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_117 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 117)) = 0x200249001001001248048040000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 117)) = 0x200000000000000000000040000000 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 117)) (-25))))) = 0x20180c325860a4c908924220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_30_117
  refine checkKAll_of_dirs (cs1 := [t_m25_30_117_7,t_m25_30_117_8,t_m25_30_117_9,t_m25_30_117_10,t_m25_30_117_11]) (aBits := [39,42,51,54,57,60,72]) (bBits := [84,96,99,102,105]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_30_117_0 ?_; refine checkKDirList_cons_tree ct_m25_30_117_1 ?_; refine checkKDirList_cons_tree ct_m25_30_117_2 ?_; refine checkKDirList_cons_tree ct_m25_30_117_3 ?_; refine checkKDirList_cons_tree ct_m25_30_117_4 ?_; refine checkKDirList_cons_tree ct_m25_30_117_5 ?_; refine checkKDirList_cons_tree ct_m25_30_117_6 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_30_117_7 ?_; refine checkKDirList_cons_tree ct_m25_30_117_8 ?_; refine checkKDirList_cons_tree ct_m25_30_117_9 ?_; refine checkKDirList_cons_tree ct_m25_30_117_10 ?_; refine checkKDirList_cons_tree ct_m25_30_117_11 ?_; rfl

def t_m25_30_120_0 : CertTree := (B 0x3d3a3734312e28 42 (P 0x4240392a) (B 0x40 57 (P 0x4f4839) (B 0x4f 102 (B 0 54 (B 0x554e 72 D (P 0x645d)) (B 0x553f 96 (P 0x4c45) (B 0x4c36 60 (P 0x645b45) (B 0 51 (P 0x666149) (B 0 84 (P 0x6c6a66) (B 0 72 (B 0x5d4e 99 (B 0 105 (P 0x2d) (X 0 LeafCert.inExtraK0)) (P 0x33)) (P 0x66645d4e))))))) (P 0x423f30))))
theorem ct_m25_30_120_0 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 39 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_120_0 = true := by rfl
def t_m25_30_120_1 : CertTree := (B 0x45423c3936 84 (P 0x4b48) (B 0 102 (P 0x3a) (B 0 51 (P 0x49) (B 0 60 (P 0x75696155) (B 0 105 (B 0x8e5a4846 54 (B 0 96 D (P 0x40)) (P 0x4f)) (P 0x4b4837))))))
theorem ct_m25_30_120_1 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 42 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_120_1 = true := by rfl
def t_m25_30_120_2 : CertTree := (B 0x493d3a3734 84 (P 0x97968d5e51) (B 0x514c42 57 (P 0x4339) (P 0x7c6c43)))
theorem ct_m25_30_120_2 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_120_2 = true := by rfl
def t_m25_30_120_3 : CertTree := (P 0x43)
theorem ct_m25_30_120_3 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_30_120_3 = true := by rfl
def t_m25_30_120_4 : CertTree := (B 0x493d3a3734 84 (P 0x82816c5e51) (B 0x514c42 57 (P 0x4339) (P 0x7c6c43)))
theorem ct_m25_30_120_4 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_120_4 = true := by rfl
def t_m25_30_120_5 : CertTree := (B 0x3f3a3734 57 (P 0x39) (B 0x43 60 (P 0x45423c) (P 0x665a559c694946)))
theorem ct_m25_30_120_5 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_120_5 = true := by rfl
def t_m25_30_120_6 : CertTree := (B 0x3431 54 (B 0 96 (P 0x543d) (P 0x4540)) (B 0 96 (P 0x4540) (B 0x36 57 (B 0x4f39 84 (P 0x5e433c) (B 0x9691635e 51 (P 0x4c) (B 0x51 72 (P 0x52) (P 0x61)))) (B 0 102 (B 0x3f3a30 60 (P 0x7f7e6a69554b46433c) (P 0x9d9669554b46)) (B 0x3a30 60 (B 0x554b46 72 (P 0x9169645a4e) (B 0x8d7e64 51 (P 0x695a43) (B 0 84 (P 0x5143) (B 0 99 (P 0x4233) (X 0 LeafCert.inExtraK0))))) (P 0x9691695a4b46))))))
theorem ct_m25_30_120_6 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 105 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_120_6 = true := by rfl
def t_m25_30_120_7 : CertTree := (B 0x3a34312e2b2824 42 (P 0x4845423f3c39332a) (B 0 54 (B 0x3733 39 (P 0x4c4643403d36) (B 0x3d36 51 (P 0x494643) (B 0 96 (P 0x494643) (P 0x4f4c)))) (B 0 57 (B 0x4f3733 39 (P 0x403d36) (B 0x3d36 72 D (P 0x66))) (B 0 96 (B 0x3733 99 (P 0x4c4946433d) (B 0x48 51 D (B 0 72 D (B 0 84 (P 0x57) (B 0 60 (P 0x66) (P 0x63)))))) (B 0 99 (P 0xa64f48433d3937) (B 0x4f 60 (P 0x4845423f3c) (B 0 39 (B 0x3da24027 51 (P 0x5b55524c494643) (B 0 105 (P 0x5e5a4b) (B 0x3c2d 72 (P 0x8b84726c) (B 0 84 (P 0x4542) (P 0x5e5b4c4948))))) (B 0x3d27 102 (B 0x553f 84 (B 0x6c5b45 51 (P 0x433c) (P 0x4c4b3c)) (P 0x4642a35b45)) (B 0x553f36 72 (B 0xa24e4b 84 (P 0x45) (P 0x42)) (P 0x8e644e))))))))))
theorem ct_m25_30_120_7 : checkOneKTree (-25) (125) 30 120 0x1200249001001001248048040000000 0x1000000000000000000000040000000 0x110c325860a4c908920000000 117 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_30_120_7 = true := by rfl
def hp1Cert_m25_30_120 : List CertTree := [t_m25_30_120_0,t_m25_30_120_1,t_m25_30_120_2,t_m25_30_120_3,t_m25_30_120_4,t_m25_30_120_5,t_m25_30_120_6,t_m25_30_120_7]

theorem checkHp1_m25_30_120 : checkKAll (-25) (125) 30 120 (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 120)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_30_120 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 30 120)) = 0x1200249001001001248048040000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000040000000 := by rfl
  have hRem : (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (-25))))) = 0x110c325860a4c908920000000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_30_120
  refine checkKAll_of_dirs (cs1 := [t_m25_30_120_4,t_m25_30_120_5,t_m25_30_120_6,t_m25_30_120_7]) (aBits := [39,42,51,54,57,60,72]) (bBits := [84,96,99,102,105,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_30_120_0 ?_; refine checkKDirList_cons_tree ct_m25_30_120_1 ?_; refine checkKDirList_cons_tree ct_m25_30_120_2 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m25_30_120_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m25_30_120_4 ?_; refine checkKDirList_cons_tree ct_m25_30_120_5 ?_; refine checkKDirList_cons_tree ct_m25_30_120_6 ?_; refine checkKDirList_cons_tree ct_m25_30_120_7 ?_; rfl

def hp0Cert_m25_30 : List (List CertTree) := [hp1Cert_m25_30_42,hp1Cert_m25_30_51,hp1Cert_m25_30_54,hp1Cert_m25_30_57,hp1Cert_m25_30_60,hp1Cert_m25_30_72,hp1Cert_m25_30_84,hp1Cert_m25_30_96,hp1Cert_m25_30_99,hp1Cert_m25_30_102,hp1Cert_m25_30_105,hp1Cert_m25_30_117,hp1Cert_m25_30_120]

theorem checkHp0_m25_30 : checkHp0Cert (-25) 0x1200249001001001248048040000000 30 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [39,42,51,54,57,60,72,84,96,99,102,105,117,120] hp0Cert_m25_30 = true := by
  unfold hp0Cert_m25_30
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_30_120 ?_
  rfl

def hp1Cert_m25_39_42 : List CertTree :=
[]

theorem checkHp1_m25_39_42 : checkKAll (-25) (56) 39 42 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 42)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_42 = true := by rfl

def hp1Cert_m25_39_51 : List CertTree :=
[]

theorem checkHp1_m25_39_51 : checkKAll (-25) (65) 39 51 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 51)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_51 = true := by rfl

def hp1Cert_m25_39_54 : List CertTree :=
[(P 0x5e5d5a585554514e4c)]

theorem checkHp1_m25_39_54 : checkKAll (-25) (68) 39 54 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 54)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_54 = true := by rfl

def hp1Cert_m25_39_57 : List CertTree :=
[(P 0x6a69635e5d5a),(B 0x6957554c 42 (P 0x635e4e) D)]

theorem checkHp1_m25_39_57 : checkKAll (-25) (71) 39 57 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 57)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_57 = true := by rfl

def hp1Cert_m25_39_60 : List CertTree :=
[(P 0x827f7c76736c6a69675e5b5855524c46),(P 0x7c6a6766645b585755524e4c),(B 0x857c76706c67615b5855524c46 42 D (B 0 51 (P 0x4b) (P 0x48))),(P 0x827f7c766c6a69665e5b5855524c46)]

theorem checkHp1_m25_39_60 : checkKAll (-25) (74) 39 60 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 60)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_60 = true := by rfl

def hp1Cert_m25_39_72 : List CertTree :=
[(P 0x67645b5755),(P 0x584846),(P 0x584846),(P 0x6c6a6766645b55524f4c4b46)]

theorem checkHp1_m25_39_72 : checkKAll (-25) (86) 39 72 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 72)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_72 = true := by rfl

def hp1Cert_m25_39_84 : List CertTree :=
[(B 0x43403d3a3731302b 57 (B 0x39 54 (B 0x4e 72 (P 0x665857545148453f36) (B 0x5e5d 51 (P 0x6463585551494633) (P 0x51494633))) (B 0 51 (B 0x49 72 (P 0x575554514e48464533) (P 0x5d585754514845423f3633)) (P 0x64637e7c6a5e58554c49))) (B 0x39 51 (B 0x574b 72 (P 0x85675e514e48464542) (B 0x885e4633 54 (P 0x49484536) (P 0x5b58554e4c))) (B 0 60 (B 0 72 (P 0x8b8885827e6c67665a4b464233) (P 0x85827e6c665e5a55484645423f3c33)) (B 0x6a5b5857554e9a907b6c695a42 54 D (B 0x45 72 D (K 0x48)))))),(B 0x64615e4643 54 (P 0x544948) (B 0x886a675445 60 (P 0x5a4f) (P 0x5b52))),(B 0x5b58935e554943403d3a37 60 (P 0x459a8b85726c695d) (B 0x6c5d4e 57 (P 0x6a634839) (B 0 51 (P 0x514842) (X 0x5448 (LeafCert.inExtraNotLoss 0x1000000040008800000020004 1 [(-67,-1)]))))),(B 0x5b58936a554c43 51 (P 0x51) (P 0x64635d51)),(P 0x575548),(B 0x5e4643 60 (P 0x5a58554f4b) (B 0x91887e5d4e 57 D (B 0x6457 54 D (K 0))))]

theorem checkHp1_m25_39_84 : checkKAll (-25) (98) 39 84 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 84)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_84 = true := by rfl

def hp1Cert_m25_39_96 : List CertTree :=
[(B 0x55524f4c46403f3d3c3a 57 (B 0x57 54 D (P 0x63)) (P 0x826a5e48)),(B 0x766a6764615b5855524f4c46433d3c3a3937312e2b 60 (P 0x33) D),(P 0x554e4b48),(B 0x916c6a6481615e5b554f4c49463d3a3731 60 (B 0x33 51 D (B 0 72 (P 0x36) (X 0 LeafCert.inExtraK0))) (P 0x4233)),(P 0x978d88856a69615a55524846453d3a3937),(P 0x6766524f3f3d3c3a3937),(B 0x6c6a696763615b5855524f4c46433d3c3a3937312e2b 60 (P 0x33) (P 0x4b))]

theorem checkHp1_m25_39_96 : checkKAll (-25) (110) 39 96 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 96)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 96)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 96)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_96 = true := by rfl

def hp1Cert_m25_39_99 : List CertTree :=
[(B 0x554f4c4946403a39373634 51 (P 0x5e5b584e423f) (B 0x916458 60 (P 0x45) (P 0x695e5b54))),(B 0x3f3734 42 (B 0x8164554e4c46434239 57 D (P 0x5b48)) (B 0x64554f4c9f994643 57 (P 0x5d817e5e39) (B 0x5839 54 (P 0x5b) (B 0x6a 84 (P 0x45) (P 0x5b45))))),(B 0x3f3a37 60 (B 0x4e403c 72 (P 0x6c69635d51464542) (B 0x635d4946 42 D (P 0x4b))) (B 0x4e40 42 (P 0x916763908e5e5a54524f) (B 0x4f49 72 (P 0x7e6c64635d464542) (B 0x645b4642 57 (P 0x513d39) (K 0x5494676339))))),(B 0 42 (P 0x635e58554c4946) (P 0x7e6463584c499f5e5546403d)),(P 0x58554c49936c61524e42),(B 0x6c4e46 42 (P 0x54514c4b4948) (B 0x825d4c4b4948 54 D (K 0))),(B 0x3f3a37 42 (B 0x615e4e49 57 (P 0x5554514845) (P 0x5855544c463d)) (B 0x645e49 60 (P 0x5a55544f4e403c) (B 0x544e40 57 (P 0x3d39) (B 0x6355 72 (K 0x4c464542) (K 0x94674c4642))))),(B 0x5e5b5855524f4c49463a393734 51 (P 0x3c) (B 0xa33c 57 (B 0x48 54 D (P 0x6a)) (P 0x6748)))]

theorem checkHp1_m25_39_99 : checkKAll (-25) (113) 39 99 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 99)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_99 = true := by rfl

def t_m25_39_102_0 : CertTree := (B 0x3331302d 96 (B 0xa339 51 (P 0x75695a514e944b48423f3c34) (B 0x34 60 (B 0x524b40 54 (P 0x6963615a4e45423f37) (B 0x3f37 72 (P 0x7f69615b514e) (P 0x64615e5b5a4e4c4946))) (B 0x69615a524f4b40 54 (P 0x37) (P 0x5e4e45423f37)))) (B 0x5e4f4c494846403d393736342e 54 D (P 0x675857553f)))
theorem ct_m25_39_102_0 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 42 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_102_0 = true := by rfl
def t_m25_39_102_1 : CertTree := (B 0x3f 60 (B 0x45974e4b46 54 (B 0x544c 42 D (P 0x49)) (P 0x645d5a55)) (B 0x97695a554e4b4946 54 D (P 0x64)))
theorem ct_m25_39_102_1 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_102_1 = true := by rfl
def t_m25_39_102_2 : CertTree := (B 0x3731 72 (B 0x4e3f3c 60 (B 0x85695a453d 42 (P 0x49) (P 0x6c635d40)) (B 0x5b5a403d 42 (B 0 57 (B 0x5449 84 (P 0x483a) (X 0x766664 (LeafCert.neitherK0 [(21,[(-52,1),(-51,1)])]))) (B 0 84 (X 0x9085847367 (LeafCert.neitherK0 [(21,[(-63,-1),(-51,1)])])) (P 0x48463a))) (B 0 57 (B 0 84 (X 0 (LeafCert.inExtraNotLoss 0 3 [(-52,-7),(-51,4),(-37,-1),(-36,-8),(-22,2)])) (P 0x48463a)) (B 0x54936449 84 (P 0x48) (P 0x57))))) (B 0 60 (B 0x613d 42 (P 0x82817e64635e4f4e4c49403936) (P 0x549794938d7e69635d5a48403633)) (B 0x614e4c403d 42 (B 0x9a7e7c693933 57 (B 0 84 (P 0x48463a) (X 0x9164 LeafCert.inExtraK0)) (P 0x6455935449)) (B 0x3633 57 (P 0x82645a4942) (B 0x6a42 84 (P 0x4b48463a30) (P 0x6664635b583f30))))))
theorem ct_m25_39_102_2 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_102_2 = true := by rfl
def t_m25_39_102_3 : CertTree := (B 0x554643403d3a373631 60 (B 0x69615a4b 42 (P 0x575449) (P 0x45)) (P 0x6a4b))
theorem ct_m25_39_102_3 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_102_3 = true := by rfl
def t_m25_39_102_4 : CertTree := (B 0x693d37 42 (P 0x82615a4e483936) (B 0x9a615a4c484036 57 (P 0x94856a585542) (B 0x736a5b5542 72 (P 0x4f49) (X 0x5d LeafCert.inExtraK0))))
theorem ct_m25_39_102_4 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_102_4 = true := by rfl
def t_m25_39_102_5 : CertTree := (B 0x8b6a52 42 (B 0x85644f4c 57 (P 0x58) (P 0x6763)) (P 0x514c49))
theorem ct_m25_39_102_5 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_102_5 = true := by rfl
def t_m25_39_102_6 : CertTree := (B 0x554643403d3a3731 72 (P 0x3c) (P 0x5d588e676463514e3f))
theorem ct_m25_39_102_6 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_102_6 = true := by rfl
def t_m25_39_102_7 : CertTree := (B 0x3128 42 (P 0x4e48463a3937) (B 0x39372e2b 51 (B 0x3d 54 (P 0x4e4c4b46403f3c2d) (B 0x55 60 (P 0x5d54514e4b4645423f3c33) (B 0x615a4c4645 72 (P 0x52514e3f) (B 0x8a7569583f3c 57 (B 0 84 (P 0x423630) (P 0x4b4836)) (P 0x51))))) (B 0x3d3c2a 54 (P 0x6355524b46403f) (B 0x553f 60 (B 0x8d69615a4b45 57 (P 0x514942) (P 0x5b544948)) (B 0x8d695a4b4645 57 (P 0x6a4948) (B 0x544948 84 (P 0x42) (P 0x63)))))))
theorem ct_m25_39_102_7 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_102_7 = true := by rfl
def t_m25_39_102_8 : CertTree := (B 0x3331302d 96 (B 0x4f4c4946393736342e 51 (P 0x6a7e615e5855) (P 0x524b48453c)) (B 0xa339 51 (B 0x5a5451944e4b48423f3c34 54 (P 0x61) (B 0x37 60 (B 0x40 57 D (B 0 84 D (P 0x43))) (P 0x5b40))) (B 0x34 54 (B 0x944f48423f37 60 (P 0x69635b5a40) (P 0x6a635b4e40)) (B 0x4f3f37 57 (P 0x6a635e574e4842) (B 0x559993908d6a5e48 72 (B 0x4e 60 (P 0x4b) (B 0 84 D (X 0 LeafCert.inExtraK0))) (P 0x64584e))))))
theorem ct_m25_39_102_8 : checkOneKTree (-25) (116) 39 102 0x49001001001248048000000000 0x40000000000000008000000000 0x20190c305860a4c900964220800 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_102_8 = true := by rfl
def hp1Cert_m25_39_102 : List CertTree := [t_m25_39_102_0,t_m25_39_102_1,t_m25_39_102_2,t_m25_39_102_3,t_m25_39_102_4,t_m25_39_102_5,t_m25_39_102_6,t_m25_39_102_7,t_m25_39_102_8]

theorem checkHp1_m25_39_102 : checkKAll (-25) (116) 39 102 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 102)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_102 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 102)) = 0x49001001001248048000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) = 0x40000000000000008000000000 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (-25))))) = 0x20190c305860a4c900964220800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_39_102
  refine checkKAll_of_dirs (cs1 := [t_m25_39_102_5,t_m25_39_102_6,t_m25_39_102_7,t_m25_39_102_8]) (aBits := [42,51,54,57,60]) (bBits := [72,84,96,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_39_102_0 ?_; refine checkKDirList_cons_tree ct_m25_39_102_1 ?_; refine checkKDirList_cons_tree ct_m25_39_102_2 ?_; refine checkKDirList_cons_tree ct_m25_39_102_3 ?_; refine checkKDirList_cons_tree ct_m25_39_102_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_39_102_5 ?_; refine checkKDirList_cons_tree ct_m25_39_102_6 ?_; refine checkKDirList_cons_tree ct_m25_39_102_7 ?_; refine checkKDirList_cons_tree ct_m25_39_102_8 ?_; rfl

def hp1Cert_m25_39_105 : List CertTree :=
[(B 0x494643403d3a312e2d2b28251c19 99 (B 0x4c3618 54 (P 0x615b5855524e) (B 0x5b55524e3f 51 (P 0x6664) (P 0x64))) (B 0x4c 54 (P 0x645b5855524e3621) (P 0x827c706c6a6764615e5b5855524e))),(B 0x524b46403d 42 (P 0x5b58554c4948) (B 0x64614c49 54 (P 0x3f) (B 0 57 D (B 0 60 (P 0x5b5a) (B 0 84 (B 0x45 72 (P 0x5d) (X 0 LeafCert.inExtraK0)) D))))),(P 0x85706c7e766764615855524c494643403d3a31302e2b2825),(B 0xa9947e6c63615a585755524643403d3c3a36312e2b28 42 (P 0x2a) (P 0x3f)),(B 0x6c6a9a9464615e5d5855524643403d3c3a312e2b28 42 (P 0x2d) (P 0x2a)),(B 0x46433d3a312e2b2a28251c 42 (P 0x5a5855524f4c4939362d) (B 0x615b5855524f4c49392d 54 (P 0x6c69676621) (P 0x7c67643621))),(B 0x4643403a 54 (P 0x615b5855524e4c49) (B 0 42 (P 0x615e5b5855524e4c49) (B 0x554c493f 57 (P 0x6357) (B 0x5e 60 (B 0x4b 96 (P 0x39) (B 0x695a 72 (P 0x51) (P 0x51))) (P 0x615b524b))))),(B 0x494643403d312e2d2b28251c19 99 (B 0x4c 54 (P 0x827c76706a6764615e5b585552) (B 0x5521 57 (P 0x82766a6764615e5b585239) (B 0 96 (B 0x39301b 51 (B 0x4e 84 (P 0x645b58524b362a) (P 0x856481615e)) (P 0x5e5b584e4b3c361e)) (P 0x4e453936241b)))) (B 0x4c3618 54 (P 0x615b5855524e) (B 0x55 57 (P 0x52) (B 0 72 (P 0x856c3f) (B 0 60 (P 0x6a63) (B 0 96 (P 0x4b4839) (B 0x6a 51 (P 0x514b) (P 0x524b))))))))]

theorem checkHp1_m25_39_105 : checkKAll (-25) (119) 39 105 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 105)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_105 = true := by rfl

def t_m25_39_117_0 : CertTree := (B 0x403731282724221f1e 51 (P 0x4e9a97949164433a3936) (B 0 105 (P 0x464543423f3c3a3936) (B 0x9c43392a 54 (B 0x3a36 96 (P 0x93908b8a5248) (P 0x58575548)) (B 0 102 (B 0x9a93554e3a362d 57 (B 0 72 (P 0x45) (B 0 84 (P 0x5851) (B 0x51 60 (P 0x54) (B 0 96 (P 0x48) (B 0 99 (K 0) (P 0x42)))))) (P 0x6a63)) (B 0x5546 57 (P 0x58908d8a6a633a) (B 0 72 (B 0x4e48 84 (P 0x675e5d54) (P 0x514b3f)) (B 0x9f9a6a4e 96 (B 0x4f48 99 (B 0x42 60 (P 0x45) (P 0x5a)) (P 0x4942)) (P 0x58574f48))))))))
theorem ct_m25_39_117_0 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 42 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_117_0 = true := by rfl
def t_m25_39_117_1 : CertTree := (B 0x403d3a37 60 D (B 0 96 D (P 0x585552514b3f3c)))
theorem ct_m25_39_117_1 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_117_1 = true := by rfl
def t_m25_39_117_2 : CertTree := (B 0x4031302d 51 (B 0x9a8d84644e463d3a3433 60 (P 0x4b) (P 0x614b)) (B 0x33 60 (B 0x36 96 (P 0x55544c469c9a948b695a52) (P 0x5b5554524e4b2e)) (B 0x9a4e3d 96 (P 0x69635554524b2e) (B 0 57 (B 0x5e4c 99 (B 0 72 (B 0 84 (P 0x5554483a) (X 0 (LeafCert.inExtraNotLoss 0 1 [(-67,-1),(-66,2),(-52,-3),(-51,-2),(-37,1),(-36,-2)]))) (B 0xa249 84 (P 0x66646354) (P 0x555448))) (P 0x4839372b)) (B 0x4c 99 (P 0x4839372b) (B 0 84 (B 0x51 72 (P 0x64635749) (P 0x5554483a)) D))))))
theorem ct_m25_39_117_2 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_117_2 = true := by rfl
def t_m25_39_117_3 : CertTree := (B 0xa35e403d3a393731 51 D (B 0 72 (P 0x6c4842) (B 0 54 (B 0x584c494642 84 (P 0x5451) (P 0x3f)) (B 0x584c494642 84 (P 0x7f67633f) (P 0x6c6a673f)))))
theorem ct_m25_39_117_3 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_117_3 = true := by rfl
def t_m25_39_117_4 : CertTree := (B 0x69403d3a3736 51 D (B 0x8d8a6152 54 (P 0x6c5b4e46) (B 0x5b46 57 (P 0x5e45) (P 0x5845))))
theorem ct_m25_39_117_4 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_117_4 = true := by rfl
def t_m25_39_117_5 : CertTree := (B 0x403d 54 (P 0x4e46) (B 0x643f 60 (P 0x8a5e5445) (B 0x826a665445 51 (P 0x675d5b) (P 0x4b46))))
theorem ct_m25_39_117_5 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_117_5 = true := by rfl
def t_m25_39_117_6 : CertTree := (B 0x403d 54 (P 0x4e46) (B 0x643f 60 (P 0x8a5e5445) (B 0x826a665445 51 (P 0x675d5b) (P 0x4b46))))
theorem ct_m25_39_117_6 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_117_6 = true := by rfl
def t_m25_39_117_7 : CertTree := (B 0x693d3a3736 51 D (B 0x8d8a6152 57 (P 0x48) (P 0x48)))
theorem ct_m25_39_117_7 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_117_7 = true := by rfl
def t_m25_39_117_8 : CertTree := (B 0xa35e403d3a393731 51 D (B 0 54 (B 0x584c494642 96 (B 0x48 60 (P 0x4533) (B 0x6933 72 D (B 0 84 (P 0x51) (P 0x3f)))) (P 0x6a48)) (B 0x584c494642 96 (P 0x6948) (B 0x6348 60 (B 0x33 72 D (B 0 84 (P 0x3f) (X 0 LeafCert.inExtraK0))) (P 0x5a33)))))
theorem ct_m25_39_117_8 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_117_8 = true := by rfl
def t_m25_39_117_9 : CertTree := (B 0x403731302d 51 (B 0x9a8d84644e463d3a3433 96 (P 0x4b) (P 0x614b)) (B 0x33 60 (B 0x36 96 (P 0x55544c469c9a948b5a52) (P 0x69635554524e4b2e)) (B 0x9a4e3d 96 (P 0x5b5554524b2e) (B 0 84 (B 0x5b 72 (B 0x9493544c 57 (B 0x553a 99 (P 0x48) (P 0x39)) (B 0x63a357 99 (P 0x2b) (P 0x49))) (B 0x5d54 99 (B 0 57 (X 0 (LeafCert.inExtraNotLoss 0x4000800200040004000000200000 1 [(-67,2),(-51,-1),(-36,1),(-22,3)])) (P 0x4846392b)) (B 0x645e 57 (P 0x48392b) (P 0x55483a)))) (B 0x885d5b 72 (B 0x54 57 (B 0 99 (P 0x66646349) (P 0x4846392b)) (B 0x643a 99 (P 0x4839) (P 0x5548))) (B 0x949354 57 (P 0x57553a) (B 0 99 (P 0x48392b) (P 0x635855))))))))
theorem ct_m25_39_117_9 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_117_9 = true := by rfl
def t_m25_39_117_10 : CertTree := (B 0x403d3a37 60 D (B 0 96 D (P 0x69615d5a524b3c)))
theorem ct_m25_39_117_10 : checkOneKTree (-25) (131) 39 117 0x200249001001001248048000000000 0x200000000000000000008000000000 0x4a0180c325860a4c900964200000 105 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_117_10 = true := by rfl
def hp1Cert_m25_39_117 : List CertTree := [t_m25_39_117_0,t_m25_39_117_1,t_m25_39_117_2,t_m25_39_117_3,t_m25_39_117_4,t_m25_39_117_5,t_m25_39_117_6,t_m25_39_117_7,t_m25_39_117_8,t_m25_39_117_9,t_m25_39_117_10]

theorem checkHp1_m25_39_117 : checkKAll (-25) (131) 39 117 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 117)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_117 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 117)) = 0x200249001001001248048000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) = 0x200000000000000000008000000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (-25))))) = 0x4a0180c325860a4c900964200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_39_117
  refine checkKAll_of_dirs (cs1 := [t_m25_39_117_6,t_m25_39_117_7,t_m25_39_117_8,t_m25_39_117_9,t_m25_39_117_10]) (aBits := [42,51,54,57,60,72]) (bBits := [84,96,99,102,105]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_39_117_0 ?_; refine checkKDirList_cons_tree ct_m25_39_117_1 ?_; refine checkKDirList_cons_tree ct_m25_39_117_2 ?_; refine checkKDirList_cons_tree ct_m25_39_117_3 ?_; refine checkKDirList_cons_tree ct_m25_39_117_4 ?_; refine checkKDirList_cons_tree ct_m25_39_117_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_39_117_6 ?_; refine checkKDirList_cons_tree ct_m25_39_117_7 ?_; refine checkKDirList_cons_tree ct_m25_39_117_8 ?_; refine checkKDirList_cons_tree ct_m25_39_117_9 ?_; refine checkKDirList_cons_tree ct_m25_39_117_10 ?_; rfl

def t_m25_39_120_0 : CertTree := (B 0x403d3734312b2724 54 (B 0x433a36 51 (B 0x463c 102 (P 0x4c49) (B 0x4e 57 (P 0x4c) (P 0x544c))) (P 0x85644e463c)) (B 0 105 (B 0x433f3a36 51 (P 0x8e64463c) (B 0x49463c 96 D (P 0x4b))) (B 0x2d 72 (P 0x674845423f) (B 0x3f 51 (B 0x463c362a 84 (P 0x454342) (P 0x8e8b8864)) (P 0x67585552514e46433c)))))
theorem ct_m25_39_120_0 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 42 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_120_0 = true := by rfl
def t_m25_39_120_1 : CertTree := (B 0x37312b1f 42 (B 0x43403d 84 (P 0x45) (P 0x8864)) (B 0x43403d3a 54 (B 0x55462d 105 (P 0x4b3f) (B 0x4921 57 (P 0x3f) (B 0x5830 96 (B 0x3c 102 (P 0x5b5224) (P 0x3924)) (P 0x2a)))) (B 0 105 (B 0x5549462d21 96 (P 0x483f2a) (B 0x52 60 (B 0x9d695a 99 (P 0x3f27) (P 0x584f)) (P 0x5b5a4b))) (B 0x462d21 96 (B 0x2a 102 (B 0x8d69645b55524f 57 (P 0x3024) (B 0x6324 72 D (P 0x42))) (B 0x55 57 (B 0x6964635e524f4924 72 D (P 0x51)) (B 0x5149483c3024 84 (P 0x6a635e) (P 0x6a6636)))) (B 0x69522a 57 (B 0x7c6a615e4b3c39 84 (P 0x36) (P 0x64)) (B 0 84 (B 0x615d3f36 102 D (P 0x4930)) (P 0x645d573f36)))))))
theorem ct_m25_39_120_1 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_120_1 = true := by rfl
def t_m25_39_120_2 : CertTree := (B 0x3a373431302d2b 42 (P 0x4e49464340) (B 0x55494643403d 96 (P 0x482a) (B 0x6452 57 D (B 0 102 (P 0x24) (B 0x614c 72 (P 0x33) (B 0 84 (B 0 60 (B 0 99 (P 0x4e45) (P 0x4527)) (P 0x675d54)) (B 0x673f 60 (B 0 99 (P 0x36) (P 0x27)) (P 0x54))))))))
theorem ct_m25_39_120_2 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_120_2 = true := by rfl
def t_m25_39_120_3 : CertTree := (B 0x3734312b 54 (P 0x636155524c494643403d3a302d) (B 0x2d 42 (P 0x7e6a6355494643403d3c3a39) (B 0xa96a5552494643403d3a 84 (P 0x8163615b) (P 0x645d))))
theorem ct_m25_39_120_3 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_120_3 = true := by rfl
def t_m25_39_120_4 : CertTree := (B 0x3734312b 57 (P 0x6a3ca05243403d) (B 0 96 (P 0x55523d9f857e694f48433c) (B 0 42 (P 0x3936) (P 0x4eac9490615a524f4c43403d3a30))))
theorem ct_m25_39_120_4 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_120_4 = true := by rfl
def t_m25_39_120_5 : CertTree := (B 0x3c3734 42 D (B 0x5243403d3a 54 (P 0x5546) (P 0x5546)))
theorem ct_m25_39_120_5 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_39_120_5 = true := by rfl
def t_m25_39_120_6 : CertTree := (B 0x37 42 (P 0x4b43) (P 0x66645e5243403d3a))
theorem ct_m25_39_120_6 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_120_6 = true := by rfl
def t_m25_39_120_7 : CertTree := (B 0x69433c37 57 (P 0x4f483d) (P 0x529c90669f9348))
theorem ct_m25_39_120_7 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_120_7 = true := by rfl
def t_m25_39_120_8 : CertTree := (B 0x43403734312b 96 (B 0x695a524f3c 54 D (P 0x46)) (P 0x615a52))
theorem ct_m25_39_120_8 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_120_8 = true := by rfl
def t_m25_39_120_9 : CertTree := (B 0x3734312b 54 (P 0x646155524c494643403d3a302d) (B 0x2d 42 (P 0x7c6a6355494643403d3c3a39) (B 0xa97c6a5552494643403d3a 84 (P 0x513f) (P 0x36))))
theorem ct_m25_39_120_9 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_120_9 = true := by rfl
def t_m25_39_120_10 : CertTree := (B 0x3a3734312d2b 42 (P 0x5849464340) (B 0x55494643403d 96 (P 0x482a) (B 0x8e696452 57 D (B 0 72 (P 0x4230) (B 0 84 (B 0 60 (B 0 99 (B 0 102 (P 0x24) (X 0 LeafCert.inExtraK0)) (P 0x4527)) (P 0x675d54)) (P 0x67583f))))))
theorem ct_m25_39_120_10 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 105 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_120_10 = true := by rfl
def t_m25_39_120_11 : CertTree := (B 0x403d3734312724 54 (B 0x55433a36 51 (P 0x4c49463c) (B 0x4e3c 102 (P 0x52) (P 0x8e64))) (B 0 105 (B 0x433a36 102 (P 0x524c4946) (P 0x9a93908d4e)) (B 0x2d 51 (B 0x433f3c362a 102 (P 0x514e463a) (B 0x9f934e 84 (P 0x42) (P 0x645d))) (B 0x554643 57 (P 0x524e3f3c3a) (B 0 96 (B 0x9f694e3f3c 99 D (P 0x48)) (B 0 60 (B 0x9f4e4b3f3c 99 D (P 0x66)) (P 0x888561523c)))))))
theorem ct_m25_39_120_11 : checkOneKTree (-25) (134) 39 120 0x1200249001001001248048000000000 0x1000000000000000000008000000000 0x304a0110c325860a4c900964220000 117 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_39_120_11 = true := by rfl
def hp1Cert_m25_39_120 : List CertTree := [t_m25_39_120_0,t_m25_39_120_1,t_m25_39_120_2,t_m25_39_120_3,t_m25_39_120_4,t_m25_39_120_5,t_m25_39_120_6,t_m25_39_120_7,t_m25_39_120_8,t_m25_39_120_9,t_m25_39_120_10,t_m25_39_120_11]

theorem checkHp1_m25_39_120 : checkKAll (-25) (134) 39 120 (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 120)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_39_120 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 39 120)) = 0x1200249001001001248048000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) = 0x1000000000000000000008000000000 := by rfl
  have hRem : (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (-25))))) = 0x304a0110c325860a4c900964220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_39_120
  refine checkKAll_of_dirs (cs1 := [t_m25_39_120_6,t_m25_39_120_7,t_m25_39_120_8,t_m25_39_120_9,t_m25_39_120_10,t_m25_39_120_11]) (aBits := [42,51,54,57,60,72]) (bBits := [84,96,99,102,105,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_39_120_0 ?_; refine checkKDirList_cons_tree ct_m25_39_120_1 ?_; refine checkKDirList_cons_tree ct_m25_39_120_2 ?_; refine checkKDirList_cons_tree ct_m25_39_120_3 ?_; refine checkKDirList_cons_tree ct_m25_39_120_4 ?_; refine checkKDirList_cons_tree ct_m25_39_120_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_39_120_6 ?_; refine checkKDirList_cons_tree ct_m25_39_120_7 ?_; refine checkKDirList_cons_tree ct_m25_39_120_8 ?_; refine checkKDirList_cons_tree ct_m25_39_120_9 ?_; refine checkKDirList_cons_tree ct_m25_39_120_10 ?_; refine checkKDirList_cons_tree ct_m25_39_120_11 ?_; rfl

def hp0Cert_m25_39 : List (List CertTree) := [hp1Cert_m25_39_42,hp1Cert_m25_39_51,hp1Cert_m25_39_54,hp1Cert_m25_39_57,hp1Cert_m25_39_60,hp1Cert_m25_39_72,hp1Cert_m25_39_84,hp1Cert_m25_39_96,hp1Cert_m25_39_99,hp1Cert_m25_39_102,hp1Cert_m25_39_105,hp1Cert_m25_39_117,hp1Cert_m25_39_120]

theorem checkHp0_m25_39 : checkHp0Cert (-25) 0x1200249001001001248048040000000 39 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [42,51,54,57,60,72,84,96,99,102,105,117,120] hp0Cert_m25_39 = true := by
  unfold hp0Cert_m25_39
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_39_120 ?_
  rfl

def hp1Cert_m25_42_51 : List CertTree :=
[]

theorem checkHp1_m25_42_51 : checkKAll (-25) (68) 42 51 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 51)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_51 = true := by rfl

def hp1Cert_m25_42_54 : List CertTree :=
[(P 0x69676663615e)]

theorem checkHp1_m25_42_54 : checkKAll (-25) (71) 42 54 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 54)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_54 = true := by rfl

def hp1Cert_m25_42_57 : List CertTree :=
[(P 0x5755544f4e4b49),(P 0x85706a6766615e5d5b5a5857554f49)]

theorem checkHp1_m25_42_57 : checkKAll (-25) (74) 42 57 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_57 = true := by rfl

def hp1Cert_m25_42_60 : List CertTree :=
[(B 0x766a64615e5b5857524f4e49 51 (P 0x514b) (P 0x5a54514b)),(B 0x665e5b5a58524f 54 (P 0x6157) (P 0x69634e))]

theorem checkHp1_m25_42_60 : checkKAll (-25) (77) 42 60 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 60)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_60 = true := by rfl

def hp1Cert_m25_42_72 : List CertTree :=
[(B 0x4f494643403d 57 (P 0x7f5d85766c695e57) (B 0x736c69675e 54 (P 0x634e) (B 0x6a645854514e 60 (P 0x3f) (K 0)))),(P 0x5e454340),(P 0x5e454340)]

theorem checkHp1_m25_42_72 : checkKAll (-25) (89) 42 72 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_72 = true := by rfl

def hp1Cert_m25_42_84 : List CertTree :=
[(B 0x403d3a34 60 (B 0x693c 57 (B 0x6a4c965e5a4939 72 (P 0x6154514e) (P 0x6c6663615751)) (P 0x5497968d7f7e7c5e5755524b494539)) (B 0x695a4c4b3c 57 (P 0x5b549188826c5e52494239) (B 0x7e7c6c64635e5749454239 54 D (B 0x51 72 D (K 0))))),(B 0x6a66645e5b584f4c4948464340 57 (P 0x5a42) (P 0x5142)),(B 0x5e4943403d3a 54 (P 0x676391816654514e3f) (P 0x585554945d514e3f)),(P 0x5a575552514b4948),(B 0x886a645e5b58544f4c4948464340 60 (P 0x57) (P 0x45))]

theorem checkHp1_m25_42_84 : checkKAll (-25) (101) 42 84 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 84)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_84 = true := by rfl

def hp1Cert_m25_42_96 : List CertTree :=
[(B 0x423c39 57 (P 0x66635d5a54514b48453d) (B 0x49483d 72 (P 0x6c69635d5a54514b45) (B 0x4f 84 (P 0x69675a88665e5743) (B 0x5e5143 60 (P 0x549966645a524b) (B 0x6c66524b40 54 (P 0x3a) (P 0x5b58)))))),(B 0x5445423f3c 57 (P 0x7f7b766a57554b483d) (B 0x4f49483d 72 (B 0x5e5751 60 (P 0x69635d4b) (P 0x524c4b40)) (P 0x5e5857514c46))),(B 0x4842 60 (B 0x8a69615245 54 (P 0x5a574b49) (P 0x555449)) (P 0x67635784615a4540)),(B 0x69615a4f494842 72 (B 0x5246 54 (K 0x514c) (P 0x57514c)) (B 0x4b 54 (P 0x6358575145) (P 0x635852514c45))),(P 0x588d88675e524f),(B 0x5445423f3c 57 (P 0x5b57554b49483d) (B 0x4f49483d 72 (P 0x635e58514c46) (B 0x8d585751 60 (P 0x5d4b) (P 0x524b))))]

theorem checkHp1_m25_42_96 : checkKAll (-25) (113) 42 96 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 96)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_96 = true := by rfl

def hp1Cert_m25_42_99 : List CertTree :=
[(B 0x2e2b 54 (B 0x645b4f4e494645434037362d 60 D (P 0x5a)) (B 0x36 72 (B 0x5da097544e3f 60 (P 0x635b58578a88615a48) (P 0x9c918a887669615a5246)) (B 0 60 (B 0x9c696146453c33 57 (B 0x885a584f494839 84 (P 0x554c43) (P 0x3a30)) (P 0x916a66635a5855524939)) (B 0xa69c69615a4f46453c 57 (P 0x634b429f7e5d5752494839) (P 0x887b756766635d494839))))),(B 0x905d55514e 72 (P 0x5754) (P 0x635b)),(B 0x433a3934 72 (P 0x5b588d845d5754514e49423c) (B 0x675e5d51 60 (P 0x524f4b4645) (P 0x63585554524c4b45423d33))),(B 0x695a45393634 57 (P 0x67665754976c6a5e433a) (P 0x635191816c646157544c43423a)),(P 0x51),(B 0x433a393634 72 (B 0x57908d845d54514e423c 60 D (X 0x6664 LeafCert.inExtraK0)) (B 0x8d64639791675e5d585751493f 60 (P 0x4645) (K 0x45))),(B 0x36333027 54 (P 0x6c6a696663615a57918e5d544e45423c39) (B 0 72 (B 0x6a5754514b48a09d944e 51 (P 0x615a37) (P 0x463734)) (B 0 51 (B 0x4b46a5a03c37 60 (P 0x876963615d5a48454240) (P 0x665e58857e756961524f4c40)) (B 0xa03c3734 57 (P 0x766a615e4b4542) (B 0x49 60 (B 0x9794917f766a524b40 84 (P 0x554f4c3a) (P 0x6758514c3a)) (P 0x756966615e5b5a524c4b403d))))))]

theorem checkHp1_m25_42_99 : checkKAll (-25) (116) 42 99 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 99)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_99 = true := by rfl

def hp1Cert_m25_42_102 : List CertTree :=
[(B 0x43403a34312e2b2a281f 54 (P 0x5a58554f4c494639362d) (B 0x4f3621 57 (B 0x5e52393024 60 (P 0x7e6a5d5a55453c) (P 0x66645d5a5551453c)) (B 0x5b524939 72 (P 0x916a665e5a8d8461584e) (B 0x6a6658 60 (B 0x6491887f696355 84 (P 0x33) (P 0x45)) (P 0x885a554b483c))))),(B 0x5b554f484643403a393634312e2d2b2a28 57 (P 0x493024) (B 0x4e 60 (B 0 84 (P 0x947c6a6382695e4c) (B 0xa67c5e574c4527 72 (P 0x3f) (P 0x3f))) (B 0x69 84 (B 0x574c4527 72 (P 0x5d) (X 0 LeafCert.inExtraK0)) (P 0x5e58574c45)))),(B 0x5e4f484643403a39363431 72 (P 0x5d585451) (P 0x54514e)),(P 0x635d5b544e4c4b494846454342403a3934),(P 0x5e5b57544c4b494846454342403a393634),(B 0x403a 51 (P 0x4b4943423c) (B 0 57 (P 0x5d5a5751484542) (B 0x4f494842 54 (B 0x4e463f 60 (B 0x524b 84 (P 0x4c45) (B 0 72 (P 0x5751) (P 0x5851))) (B 0x69524b 84 (P 0x45) (P 0x63))) (B 0x69554e463f 72 (P 0x5e5851) (B 0x5851 60 (P 0x4b) (B 0 84 (P 0x45) (P 0x5d))))))),(B 0x4c4946433d3a34312e2b281f1c 96 (B 0x4f 54 (P 0x857f7c6c6a696764615e5b58552d) (B 0x552d 57 (P 0x85827f7c6c6964615e5b5839) (B 0xb8615824 72 (P 0x67a07b6c6a64574e) (P 0x67645e5b574e)))) (B 0x4f391b 54 (P 0x5e5b58554e3f) (P 0x645e5b58554e3f)))]

theorem checkHp1_m25_42_102 : checkKAll (-25) (119) 42 102 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_102 = true := by rfl

def t_m25_42_105_0 : CertTree := (B 0x463734302e2d2b251f 54 (P 0x5b5855524e4b4943403f3a3921) (B 0 60 (P 0x90875a55544b4842403f3c3927) (B 0x69645a49403c 57 (P 0x4f3f3d3924) (P 0x817c675e5b52423d39))))
theorem ct_m25_42_105_0 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_105_0 = true := by rfl
def t_m25_42_105_1 : CertTree := (B 0x4f4e494340 51 (P 0x5b55524b) (P 0x5b5855524b))
theorem ct_m25_42_105_1 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_105_1 = true := by rfl
def t_m25_42_105_2 : CertTree := (B 0x3d 60 (B 0x6955403c 51 (B 0x514b494846423f 72 D (P 0x4c)) (P 0x5d5a52494642)) (B 0x6a5e5a524940 51 (P 0x666146) (B 0x964b46 72 (P 0x51) (P 0x6351))))
theorem ct_m25_42_105_2 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_105_2 = true := by rfl
def t_m25_42_105_3 : CertTree := (B 0x69554642403d 84 (P 0x6c57433f) (B 0x5b5148433f 51 (P 0x49) (P 0x524b)))
theorem ct_m25_42_105_3 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_105_3 = true := by rfl
def t_m25_42_105_4 : CertTree := (P 0x66614f4b493634)
theorem ct_m25_42_105_4 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_105_4 = true := by rfl
def t_m25_42_105_5 : CertTree := (B 0x46423d3934302e2d2b 51 (P 0x5249) (B 0x6c69675e5d5b585249403c37 72 (P 0x4c) (X 0 LeafCert.inExtraK0)))
theorem ct_m25_42_105_5 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_105_5 = true := by rfl
def t_m25_42_105_6 : CertTree := (B 0x463c393734302e2d2b251f 60 (B 0 57 (P 0x5d5a52514b48423f3d24) (B 0x6949453d 54 (P 0x4e3a21) (B 0x529a8e615d5b48 72 (P 0x4f) (P 0x634f)))) (P 0x645d57549a975a524b48454027))
theorem ct_m25_42_105_6 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_105_6 = true := by rfl
def t_m25_42_105_7 : CertTree := (B 0x342e2d2b251f1c 54 (B 0xa2433d3a 51 (P 0x615b5a5887645e554f49) (B 0 96 (P 0x7c6a69676664615e5b5855524f491e) (B 0x1e 57 (P 0x615e524f4e493f3c24) (B 0xa6978b5a5239 60 (B 0x69553c 72 (P 0x5e4f4b) (P 0x48)) (P 0x635d8a67665b553c))))) (B 0x3f393621 60 (B 0x90695548423c 96 (B 0x40 51 (P 0x524f4b37) (B 0x5d5a4b46 57 (P 0x54) (P 0x513d))) (P 0x544f40)) (B 0 51 (B 0x4946 96 (B 0x3c37 84 (P 0x5b91856c5d4b) (B 0 57 (P 0x6a67665e524f43) (P 0x8e6c615e58483d))) (P 0x7869645a4b3c37)) (B 0x46 96 (P 0x544f4b494543403c37) (B 0x4b3c37 72 (P 0x6a64635d5b544f) (P 0x6651979190877c63614f))))))
theorem ct_m25_42_105_7 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_105_7 = true := by rfl
def t_m25_42_105_8 : CertTree := (B 0x4643403734312e 51 D (B 0 54 D (B 0 96 D (B 0 99 (B 0xa64f4c493630 72 (B 0x644e 57 D (P 0x39)) (P 0x63615e5b58524e)) (B 0xa6905e4f4c3630 57 (P 0x5148) (B 0x5239 60 (P 0x513c) (P 0x665b5a)))))))
theorem ct_m25_42_105_8 : checkOneKTree (-25) (122) 42 105 0x249001001001248040000000000 0x200000000000000040000000000 0x30480190c225860a4c908964204820 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_105_8 = true := by rfl
def hp1Cert_m25_42_105 : List CertTree := [t_m25_42_105_0,t_m25_42_105_1,t_m25_42_105_2,t_m25_42_105_3,t_m25_42_105_4,t_m25_42_105_5,t_m25_42_105_6,t_m25_42_105_7,t_m25_42_105_8]

theorem checkHp1_m25_42_105 : checkKAll (-25) (122) 42 105 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 105)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_105 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 105)) = 0x249001001001248040000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) = 0x200000000000000040000000000 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (-25))))) = 0x30480190c225860a4c908964204820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_42_105
  refine checkKAll_of_dirs (cs1 := [t_m25_42_105_5,t_m25_42_105_6,t_m25_42_105_7,t_m25_42_105_8]) (aBits := [51,54,57,60,72]) (bBits := [84,96,99,102]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_42_105_0 ?_; refine checkKDirList_cons_tree ct_m25_42_105_1 ?_; refine checkKDirList_cons_tree ct_m25_42_105_2 ?_; refine checkKDirList_cons_tree ct_m25_42_105_3 ?_; refine checkKDirList_cons_tree ct_m25_42_105_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_42_105_5 ?_; refine checkKDirList_cons_tree ct_m25_42_105_6 ?_; refine checkKDirList_cons_tree ct_m25_42_105_7 ?_; refine checkKDirList_cons_tree ct_m25_42_105_8 ?_; rfl

def hp1Cert_m25_42_117 : List CertTree :=
[(B 0x342b 96 (P 0x615a54514e4845423f3c3936) (B 0 54 (P 0x4e4b484542403f3c3936) (B 0x4036 105 (P 0x4837) (B 0 57 (B 0x39 102 (P 0x554c969390876a694f3a30) (B 0x6a30 60 (P 0x84827f694f453c) (B 0x4f46453c 72 (P 0x524b49483f) (P 0x5a57524948)))) (B 0x4339 72 (B 0x5248 102 (B 0x6a4e30 84 (P 0x4945) (P 0x5855544b)) (P 0x615a58514e3f3a30)) (B 0x585248 102 (P 0x5b5a514b49423f30) (B 0x513a30 84 (B 0x6742 60 (P 0x5b5554463c) (P 0x645b55543c)) (B 0x5b4b42 60 (B 0x463c 99 (P 0x3d33) (P 0x4f45)) (B 0x463c 99 (X 0x5a LeafCert.inExtraK0) (P 0x3d33)))))))))),(B 0x433f39 72 (P 0x5754514e4845) (B 0 84 (P 0x5554514e484542) (B 0 96 (B 0x4840 60 (B 0x5a52 99 (P 0x45) (P 0x67643d)) (P 0x978569615a52)) (P 0x675d57554840)))),(B 0x3934 54 (P 0x4c494643) (B 0x464337 72 (P 0x855e4e3f) (B 0x584e493f 84 (P 0x7e766a67645d55) (P 0x675d51)))),(B 0x3934 54 (P 0x6c644e4645433f) (B 0x464337 84 (P 0x5a584f499f9c996c6455) (B 0x9f9c9964 57 (P 0x5a4c49) (P 0x5a584f4c494542)))),(P 0x6c5848454340),(P 0x4b4843),(B 0x4039 54 (P 0x945a4e4846) (B 0x694637 72 (P 0x786c3f) (P 0x58499f8a8861524e3f))),(B 0x3934 54 (P 0x5d574f4e4645433f) (B 0x464337 96 (P 0x5b4c9f9c8a69615a52484036) (P 0x75665a574f4536))),(B 0x3934 54 (P 0x4c494643) (B 0x464337 72 (B 0 84 (P 0x8e676458554e) (P 0x94908b817c5e)) (P 0x6a639967584e493f))),(B 0x4b433f39 96 D (B 0x4840 102 (P 0x4e46) (B 0x46 57 (P 0x3a) (B 0x42 72 D (P 0x6a)))))]

theorem checkHp1_m25_42_117 : checkKAll (-25) (134) 42 117 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 117)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_117 = true := by rfl

def t_m25_42_120_0 : CertTree := (B 0x2a2421 54 (P 0x5e5b5852968b4f4c4946403d3a342e2d2b22) (B 0x2d 99 (B 0xa9a63c3936342b 102 (B 0x5d5497918e4e 60 (P 0x46) (P 0x31)) (B 0x4e3a 60 (P 0x484531) (B 0 96 (P 0x54484340) (P 0x8a645a54)))) (B 0 72 (B 0x48a6a09d3f34 102 (P 0x4f978e8261544e) (B 0x4e 60 (P 0x826c63615d544b4531) (B 0x6128 96 (P 0x575452514f4b42) (P 0x645a9f99635b54)))) (B 0x34 57 (B 0x483d3c393330 105 (B 0x514642 84 (P 0x5e4f4e4b43) (P 0x675e58)) (P 0x5e58514f4c462e25)) (B 0x3d 105 (B 0x978e88574f48463c3933302e25 84 (P 0x43) (P 0x5d58)) (B 0x4830 96 (P 0x5da28e695a55514f423c39332e) (B 0x61584f4239372e 84 (P 0x6a67665e57494340) (B 0x514b4340 60 (B 0x6c6463 102 (P 0x3328) (P 0x453a)) (P 0x6c64633c)))))))))
theorem ct_m25_42_120_0 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_120_0 = true := by rfl
def t_m25_42_120_1 : CertTree := (B 0x403d3a342e 105 (P 0x4b4842) (B 0x4e3c 57 (P 0x4b4842) (B 0x4330 99 (P 0x36) (B 0x4f42 96 (B 0x39 60 (B 0 102 (B 0x694633 84 (P 0x4b45) (P 0x524b)) (B 0x46 72 (B 0xa6523f 84 (P 0x58) (P 0x45)) (P 0x5d523f))) (B 0 102 (B 0x46 72 (P 0x63523f) (P 0x57a6523f)) (B 0x694633 72 (P 0x4b3f) (P 0x8e52)))) (B 0x39 84 (B 0x574b 60 (B 0x45 72 (P 0x51) (P 0x51)) (P 0x45)) (P 0x5e4b))))))
theorem ct_m25_42_120_1 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_120_1 = true := by rfl
def t_m25_42_120_2 : CertTree := (B 0x4e3c3a393330 72 (P 0x8e8a826661545142) (B 0x9652513d 84 (P 0x5e5d) (P 0x6766)))
theorem ct_m25_42_120_2 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_120_2 = true := by rfl
def t_m25_42_120_3 : CertTree := (B 0x4e3c312d2a 57 (P 0x75695d55544b48454239373330) (B 0x555443423730 72 (P 0xa563574ba6a05d5146453f) (B 0x514634 84 (P 0x58524c45403a) (P 0x646339a68e5d5845))))
theorem ct_m25_42_120_3 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_120_3 = true := by rfl
def t_m25_42_120_4 : CertTree := (B 0x614e4b483f3d3c3937 60 (P 0x696354524c) (P 0x46))
theorem ct_m25_42_120_4 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_42_120_4 = true := by rfl
def t_m25_42_120_5 : CertTree := (B 0x6c644b48403d 57 D (P 0x514342))
theorem ct_m25_42_120_5 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_120_5 = true := by rfl
def t_m25_42_120_6 : CertTree := (B 0x4e3c3937 57 (P 0x6c66615a554b48423330) (B 0x5a55484230 72 (B 0xa64b3f 60 (P 0x5d57528863) (P 0x46)) (B 0x5134 84 (P 0x5e585752403a) (P 0x645857))))
theorem ct_m25_42_120_6 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_120_6 = true := by rfl
def t_m25_42_120_7 : CertTree := (B 0x4e3c3a3936 96 (P 0x554b4837) (B 0x37 72 (P 0x3d) (B 0x4f 60 (P 0x46) (B 0 57 (B 0x5d915242 84 (X 0x5e49 LeafCert.inExtraK0) (P 0x43)) (B 0x42 84 (X 0x82665e5d5849 LeafCert.inExtraK0) (P 0x5d5857494843))))))
theorem ct_m25_42_120_7 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_120_7 = true := by rfl
def t_m25_42_120_8 : CertTree := (B 0x3c312d2a 57 (P 0x87695d55544b48454239373330) (B 0x555443423730 72 (P 0xa5635d5751a6a04b46453f) (B 0x514634 84 (B 0x5d58a6875e45 96 (B 0x2e 99 (P 0x2b) (X 0 LeafCert.inExtraK0)) (P 0x392e)) (P 0x58524c45403a))))
theorem ct_m25_42_120_8 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_120_8 = true := by rfl
def t_m25_42_120_9 : CertTree := (B 0x4e3c3a393330 72 (P 0x646361523d) (B 0x9751 96 (P 0x524f4b37) (B 0x66524b37 99 (B 0x5e4834 60 (P 0x40) (B 0 84 (P 0x43) (B 0 102 (P 0x31) (K 0)))) (P 0x675e4834))))
theorem ct_m25_42_120_9 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 105 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_120_9 = true := by rfl
def t_m25_42_120_10 : CertTree := (B 0x4e4b4845423c3927 54 (P 0x40) (P 0x9f545140))
theorem ct_m25_42_120_10 : checkOneKTree (-25) (137) 42 120 0x1200249001001001248040000000000 0x1000000000000000000040000000000 0x104a0110c325860a4c908964200000 117 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_42_120_10 = true := by rfl
def hp1Cert_m25_42_120 : List CertTree := [t_m25_42_120_0,t_m25_42_120_1,t_m25_42_120_2,t_m25_42_120_3,t_m25_42_120_4,t_m25_42_120_5,t_m25_42_120_6,t_m25_42_120_7,t_m25_42_120_8,t_m25_42_120_9,t_m25_42_120_10]

theorem checkHp1_m25_42_120 : checkKAll (-25) (137) 42 120 (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 120)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_42_120 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 42 120)) = 0x1200249001001001248040000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) = 0x1000000000000000000040000000000 := by rfl
  have hRem : (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (-25))))) = 0x104a0110c325860a4c908964200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_42_120
  refine checkKAll_of_dirs (cs1 := [t_m25_42_120_5,t_m25_42_120_6,t_m25_42_120_7,t_m25_42_120_8,t_m25_42_120_9,t_m25_42_120_10]) (aBits := [51,54,57,60,72]) (bBits := [84,96,99,102,105,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_42_120_0 ?_; refine checkKDirList_cons_tree ct_m25_42_120_1 ?_; refine checkKDirList_cons_tree ct_m25_42_120_2 ?_; refine checkKDirList_cons_tree ct_m25_42_120_3 ?_; refine checkKDirList_cons_tree ct_m25_42_120_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_42_120_5 ?_; refine checkKDirList_cons_tree ct_m25_42_120_6 ?_; refine checkKDirList_cons_tree ct_m25_42_120_7 ?_; refine checkKDirList_cons_tree ct_m25_42_120_8 ?_; refine checkKDirList_cons_tree ct_m25_42_120_9 ?_; refine checkKDirList_cons_tree ct_m25_42_120_10 ?_; rfl

def hp0Cert_m25_42 : List (List CertTree) := [hp1Cert_m25_42_51,hp1Cert_m25_42_54,hp1Cert_m25_42_57,hp1Cert_m25_42_60,hp1Cert_m25_42_72,hp1Cert_m25_42_84,hp1Cert_m25_42_96,hp1Cert_m25_42_99,hp1Cert_m25_42_102,hp1Cert_m25_42_105,hp1Cert_m25_42_117,hp1Cert_m25_42_120]

theorem checkHp0_m25_42 : checkHp0Cert (-25) 0x1200249001001001248048040000000 42 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [51,54,57,60,72,84,96,99,102,105,117,120] hp0Cert_m25_42 = true := by
  unfold hp0Cert_m25_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_42_120 ?_
  rfl

end Gk04
