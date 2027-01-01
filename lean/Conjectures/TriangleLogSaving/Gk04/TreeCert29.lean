import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p9_2_42 : List CertTree :=
[(P 0x6a69),(P 0x6f6b6a6766)]

theorem checkHp1_p9_2_42 : checkKAll (9) (53) 2 42 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 42)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_42 = true := by rfl

def hp1Cert_p9_2_50 : List CertTree :=
[(P 0x6d6765),(P 0x6e67656160)]

theorem checkHp1_p9_2_50 : checkKAll (9) (61) 2 50 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_50 = true := by rfl

def hp1Cert_p9_2_57 : List CertTree :=
[(P 0x6a615b5a),(P 0x63),(P 0x6763605e),(B 0x6e635e5c5a58 21 (P 0x6b61) (B 0x9b947a 26 (P 0x66) (B 0 30 (P 0x69) (B 0 35 (B 0 17 (B 0 42 (K 0) D) (P 0x64)) (P 0x6f)))))]

theorem checkHp1_p9_2_57 : checkKAll (9) (68) 2 57 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 57)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_57 = true := by rfl

def hp1Cert_p9_2_65 : List CertTree :=
[(B 0x5f5b56 26 (P 0x6a) (P 0x6a9a6d)),(B 0x5f5d5b5a565552 21 (P 0x5c) (P 0x6b64))]

theorem checkHp1_p9_2_65 : checkKAll (9) (76) 2 65 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 65)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_65 = true := by rfl

def hp1Cert_p9_2_71 : List CertTree :=
[(B 0x5e59 17 (P 0x7064) (P 0x61)),(P 0x645b595855525150),(P 0x615e59555251504e),(B 0x635e5955 21 (P 0x56) (P 0x65)),(P 0x5e5b59)]

theorem checkHp1_p9_2_71 : checkKAll (9) (82) 2 71 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 71)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_71 = true := by rfl

def hp1Cert_p9_2_72 : List CertTree :=
[(B 0x544f 42 (B 0x98695b51 30 (P 0x6c) (P 0x6a)) D),(P 0x776b68615e),(P 0x887a6e6461),(B 0x5f54524f4e4b 42 (P 0x7a6e69) D),(B 0x59504f4b47 21 (P 0x7774685d56) (P 0x96749e68))]

theorem checkHp1_p9_2_72 : checkKAll (9) (83) 2 72 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 72)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_72 = true := by rfl

def hp1Cert_p9_2_77 : List CertTree :=
[(B 0x625f53 21 (P 0x5c) (B 0 42 (P 0x8a7da0897a) D)),(B 0x67585352514f4c4b4a 42 (P 0x7b62) D),(P 0x5e5b53),(P 0x6a58),(B 0x725f53514f 42 (B 0x6c5d 35 D (B 0x5b 26 (P 0x52) (B 0 30 (P 0x56) (B 0 50 D (K 0))))) D),(B 0x5f5b53524f4e4b4a 26 (P 0x6761554c) (P 0x7c6455)),(B 0x5e535251 26 D (P 0x6d61)),(P 0x786254534e4b4a46)]

theorem checkHp1_p9_2_77 : checkKAll (9) (88) 2 77 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 77)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_77 = true := by rfl

def hp1Cert_p9_2_86 : List CertTree :=
[(B 0x4541403c3a38 42 (P 0x7a6bb1b0afadac6962) D),(P 0x64a9615d55514f4e4b46434241403c3a38),(P 0x675b56524f4e4b4a49434241),(B 0x5b514e4b4a 17 (P 0x64) (P 0x64)),(P 0x56),(B 0x564e4b4a464241 42 (P 0x655c54) D),(B 0x5e59514e4b464342413c3a38 26 (P 0x6d615b4940) (P 0x6d554f40)),(B 0x784f4e4b4a46 42 (P 0x9b8c8a7d) D)]

theorem checkHp1_p9_2_86 : checkKAll (9) (97) 2 86 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 86)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_86 = true := by rfl

def hp1Cert_p9_2_87 : List CertTree :=
[(B 0x454342403f3d3c 42 (B 0x4eb069 77 (P 0x55524f4c49) (B 0xb2af62 65 (B 0x7a5b58 30 (P 0x71) (P 0x6e)) (P 0x6f5b58))) D),(B 0x6c5d54 21 (P 0x6864) (P 0x55)),(P 0x8b746d6966615a524e),(B 0x5a52 17 D (P 0x736f6c)),(B 0x6b5f55524e4d 42 (P 0x726f69645b) D),(P 0xa778594e4c4745),(B 0x6c5d54 21 (P 0x7768) (P 0x55)),(B 0x62534e45403f 21 (P 0x4f46) (B 0x5d46 26 (P 0x70695a524c4b) (P 0x69554b))),(B 0x413c38 42 (B 0x6962 21 (P 0x56504a4947) (B 0x5c4a 30 (P 0x6b5f5950) (P 0xb9b8b29b8c7d655f59))) D)]

theorem checkHp1_p9_2_87 : checkKAll (9) (98) 2 87 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 87)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 87)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 87)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_87 = true := by rfl

def hp1Cert_p9_2_96 : List CertTree :=
[(B 0x4845433f3c3a3937 17 (P 0x4f4642403d) (B 0x605142 42 (P 0x6962) D)),(P 0x52514e4c494845434240),(P 0x51504e),(P 0x605c564e494845434140)]

theorem checkHp1_p9_2_96 : checkKAll (9) (107) 2 96 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 96)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 96)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 96)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_96 = true := by rfl

def hp1Cert_p9_2_107 : List CertTree :=
[(B 0x473534312e2d2c 21 (P 0x77685c504d4a4441403f3b) (B 0x41 42 (B 0x50 87 (B 0x69423c33 30 (P 0x4e4c4a44) (B 0xc1716244 57 D (P 0x6f5f))) (P 0x72623ac4bbad9c7a6b693f)) D)),(B 0x49474440 21 (P 0x77685c5041) (P 0x555041)),(P 0x77685c504d4744),(P 0x55),(P 0x4e4a47),(B 0x4f4e47434241 26 D (P 0x5540)),(B 0x4e474241 72 (P 0x5044) (B 0x987851 30 (P 0x7544) (P 0x5644))),(B 0x66604e48474543413c3a393534 30 (P 0x44) (P 0x75))]

theorem checkHp1_p9_2_107 : checkKAll (9) (118) 2 107 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 107)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 107)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 107)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_107 = true := by rfl

def hp1Cert_p9_2_110 : List CertTree :=
[(B 0x3e32312e2d2b29 21 (P 0x4d4c4a44434241403c3b38) (B 0 42 (B 0x4d 17 (P 0xb8b7b5b26250413c3433) (P 0x625f46bebcbbbab9b8b7503734)) D)),(B 0x4b3e3c3433322d29 21 (P 0x4e4d4a4342413b2c) (B 0x4d 42 (B 0x897a6b41 5 (P 0x504c46) (B 0x3d2e2b 30 (P 0x5349443a35) (B 0 71 (P 0xb2ab996861) (B 0 86 (P 0x4f49403a31) (B 0 87 (P 0x4e493f3a30) (B 0 57 (B 0x7150 72 (P 0x5d3f) (B 0x7b6c5f 65 (B 0 77 D (B 0 35 (B 0x3a 50 (K 0) (P 0x49)) (B 0x3a 50 (P 0x49) (K 0)))) (P 0x46))) (P 0x8f7150))))))) D)),(P 0x4e4d4b4a4342),(B 0x70664b43423e3c3433322d29 42 (P 0x38) D),(P 0xb0a27556534a4342),(B 0xb0a9705b43423e3c 42 (P 0x9773716541) D),(B 0x65564d4b4342 35 (P 0x9e6c62) (P 0x9e8f7b7162)),(B 0x684b43423e3c 42 (P 0x38) D),(B 0xb0a9705b43423e3c 65 D (B 0x7346 42 (P 0x976541) D)),(B 0x704b43423e3c3433322d29 42 (P 0x38) D),(B 0x4543423e 30 (P 0x755341) (P 0x53514441)),(B 0x60483e3c 17 (P 0x524e4b4543423d) (B 0xc1534543423734 42 (P 0x4d) D)),(B 0xcd3e32312d2b29 21 (P 0x4d4a44434241403c3b38) (B 0x47 42 (B 0x4d 17 (P 0x9c7a6b625046413c3433) (P 0x625f46bfbebbbab9b8503734)) D))]

theorem checkHp1_p9_2_110 : checkKAll (9) (121) 2 110 (Nat.land 0x480100c021820204040844220024 (rangeMask 2 110)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 110)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 110)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_2_110 = true := by rfl

def hp0Cert_p9_2 : List (List CertTree) := [hp1Cert_p9_2_42,hp1Cert_p9_2_50,hp1Cert_p9_2_57,hp1Cert_p9_2_65,hp1Cert_p9_2_71,hp1Cert_p9_2_72,hp1Cert_p9_2_77,hp1Cert_p9_2_86,hp1Cert_p9_2_87,hp1Cert_p9_2_96,hp1Cert_p9_2_107,hp1Cert_p9_2_110]

theorem checkHp0_p9_2 : checkHp0Cert (9) 0x480100c021820204040844220024 2 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [5,17,21,26,30,35,42,50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_2 = true := by
  unfold hp0Cert_p9_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_2_110 ?_
  rfl

def hp1Cert_p9_5_42 : List CertTree :=
[(B 0x746f6b6967605a 17 D (B 0x73 21 (P 0x61) (B 0 30 D (K 0))))]

theorem checkHp1_p9_5_42 : checkKAll (9) (56) 5 42 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 42)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_42 = true := by rfl

def hp1Cert_p9_5_50 : List CertTree :=
[(P 0x6e6a6561)]

theorem checkHp1_p9_5_50 : checkKAll (9) (64) 5 50 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 50)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_50 = true := by rfl

def hp1Cert_p9_5_57 : List CertTree :=
[(B 0x6463 35 (B 0x766f 21 (P 0x61) (B 0 30 (P 0x6a) (X 0 LeafCert.inExtraK0))) (P 0x67)),(B 0x6e635e5b5a 17 D (B 0x5d 42 (B 0x60 21 (P 0x61) (B 0 26 (P 0x66) (B 0 30 (P 0x6a) (B 0 35 (P 0x67) (K 0))))) D))]

theorem checkHp1_p9_5_57 : checkKAll (9) (71) 5 57 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 57)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_57 = true := by rfl

def hp1Cert_p9_5_65 : List CertTree :=
[(P 0x6a),(P 0x605f5b565552),(B 0x736e5b565554524e4d 42 (B 0x51 21 (P 0x4a) (B 0 26 (P 0x4f) (B 0 30 D (B 0 35 (X 0x7d6f LeafCert.inExtraK0) (X 0x6f67 LeafCert.inExtraK0))))) D)]

theorem checkHp1_p9_5_65 : checkKAll (9) (79) 5 65 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 65)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_65 = true := by rfl

def hp1Cert_p9_5_71 : List CertTree :=
[(P 0x675b59585554),(P 0x6a5e59585554),(B 0x5e5b595554 17 D (P 0x7358))]

theorem checkHp1_p9_5_71 : checkKAll (9) (85) 5 71 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 71)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_71 = true := by rfl

def hp1Cert_p9_5_72 : List CertTree :=
[(P 0x64),(P 0x5d),(B 0x6763605d58 42 D D),(B 0xa35f5b 30 (P 0x786e6b) (P 0x9e716e)),(B 0x5d595850 21 (P 0x74) (P 0x64))]

theorem checkHp1_p9_5_72 : checkKAll (9) (86) 5 72 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 72)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_72 = true := by rfl

def hp1Cert_p9_5_77 : List CertTree :=
[(P 0x5b),(P 0x7c706d615b555453514e),(P 0x5e5b),(P 0x6a61),(B 0x5a555453 30 (P 0x56) (P 0x8a7b6c)),(P 0x5b),(B 0x5e555453514f4e 42 (P 0x69) D),(P 0x625b555453)]

theorem checkHp1_p9_5_77 : checkKAll (9) (91) 5 77 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 77)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_77 = true := by rfl

def hp1Cert_p9_5_86 : List CertTree :=
[(P 0x705a585251),(P 0x5e585554514f4e),(B 0x5c545251 21 (P 0x74) (P 0x56))]

theorem checkHp1_p9_5_86 : checkKAll (9) (100) 5 86 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 86)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_86 = true := by rfl

def hp1Cert_p9_5_87 : List CertTree :=
[(P 0x75705d5a4e),(P 0x877f7d696663514e),(B 0x605d514f4e49 42 (B 0x54 26 (P 0x5b4c) (B 0x4c 50 (P 0x63) (B 0x5c 35 D (P 0x73)))) D),(P 0x534c4a),(B 0x4946454241 42 (P 0x6b58afadaca269) D)]

theorem checkHp1_p9_5_87 : checkKAll (9) (101) 5 87 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 87)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 87)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_87 = true := by rfl

def hp1Cert_p9_5_96 : List CertTree :=
[(P 0x54514f4e),(P 0x565251504c48),(P 0x7c75615a545251),(P 0x51),(P 0x51),(P 0x51),(B 0x4a484541 17 (P 0x595642) (P 0x6052514c))]

theorem checkHp1_p9_5_96 : checkKAll (9) (110) 5 96 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 96)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 96)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 96)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_96 = true := by rfl

def hp1Cert_p9_5_107 : List CertTree :=
[(B 0xbb4c4b494744433a 42 (P 0x8b7b62) D),(B 0x504d4a494744 42 D D),(B 0x704745413f3a36353130 42 (P 0x55504c463e) D),(P 0x5453514a474544),(B 0x705e474541403f37363130 42 (B 0x6a625b50463e35 50 (P 0x493d) (P 0x7d6f3d)) D),(P 0x605c5651504d47453f3e36),(B 0x4c474544413f 42 (P 0x3e) D),(B 0x70474541403f37363130 42 (B 0x65625b50463e35 50 (P 0x49) (P 0x857d493d)) D),(B 0x704c4745413f3a36353130 42 (P 0x50463e) D),(B 0x69514c474541 30 (P 0x78534a44) (P 0x7d786f44)),(P 0x957569604845413f3d3c3a)]

theorem checkHp1_p9_5_107 : checkKAll (9) (121) 5 107 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 107)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 107)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 107)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_107 = true := by rfl

def hp1Cert_p9_5_110 : List CertTree :=
[(B 0x41403f3e3d3a 77 (P 0x4c4643) (B 0xae61b54c 30 (P 0xa1746544) (P 0x5b44))),(B 0x66453e3a373632 42 (P 0xa6a5624d) D),(P 0xad787456534544),(B 0x4544403f3e 42 (B 0x8a7a6b554d41 57 (B 0x50 72 (P 0x5842) (B 0x5f 50 (P 0x7d) (B 0x7d 65 (B 0 71 (P 0x43) (B 0 77 D (X 0 LeafCert.inExtraK0))) (P 0x49)))) (P 0x585150)) D),(B 0x6b625c4d464544 57 (B 0x6f50 71 (P 0x43) (B 0 72 (P 0x42) (B 0 50 (B 0 65 (K 0) (P 0x49)) (P 0x7d)))) (P 0x5150)),(P 0xa6704c464544403f3e),(B 0x72696354514c454442 30 (P 0x7141) (P 0x5341)),(B 0xafa16960514845443f3e3a3937 42 (P 0x6c62) D),(B 0x3e3231302e 21 (P 0xa35c4f4d4a474441403f3b38) (B 0x47 96 (P 0x75696048453f3936) (B 0x36 42 (B 0x4d 30 (P 0x625f59565350454441) (P 0x9c96908f7b7162535041)) D)))]

theorem checkHp1_p9_5_110 : checkKAll (9) (124) 5 110 (Nat.land 0x480100c021820204040844220024 (rangeMask 5 110)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 110)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_5_110 = true := by rfl

def hp0Cert_p9_5 : List (List CertTree) := [hp1Cert_p9_5_42,hp1Cert_p9_5_50,hp1Cert_p9_5_57,hp1Cert_p9_5_65,hp1Cert_p9_5_71,hp1Cert_p9_5_72,hp1Cert_p9_5_77,hp1Cert_p9_5_86,hp1Cert_p9_5_87,hp1Cert_p9_5_96,hp1Cert_p9_5_107,hp1Cert_p9_5_110]

theorem checkHp0_p9_5 : checkHp0Cert (9) 0x480100c021820204040844220024 5 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [17,21,26,30,35,42,50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_5 = true := by
  unfold hp0Cert_p9_5
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_5_110 ?_
  rfl

def hp1Cert_p9_17_42 : List CertTree :=
[(P 0x7265),(P 0x715e),(B 0x857d7a6f6d6b63615a 30 D (K 0))]

theorem checkHp1_p9_17_42 : checkKAll (9) (68) 17 42 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 42)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_42 = true := by rfl

def hp1Cert_p9_17_50 : List CertTree :=
[(P 0x6e6b65625c5a555452)]

theorem checkHp1_p9_17_50 : checkKAll (9) (76) 17 50 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 50)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_50 = true := by rfl

def hp1Cert_p9_17_57 : List CertTree :=
[(P 0x6865634a),(P 0x656360),(B 0x947a706e63605e55524e4c4b 42 (P 0x6c) D)]

theorem checkHp1_p9_17_57 : checkKAll (9) (83) 17 57 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 57)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 57)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_57 = true := by rfl

def hp1Cert_p9_17_65 : List CertTree :=
[(B 0x857d6e6a6764616056 42 (P 0x5c5a) D),(P 0x6c64615f5c5b),(B 0x7c756e6a605a5552514d 42 (B 0x7b5d 35 (X 0x6458 LeafCert.inExtraK0) (X 0x6458 LeafCert.inExtraK0)) D),(B 0x6b605f5b564e4d4c 42 D D)]

theorem checkHp1_p9_17_65 : checkKAll (9) (91) 17 65 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 65)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_65 = true := by rfl

def hp1Cert_p9_17_71 : List CertTree :=
[(B 0x8e7c7463605d5b594f4b47 42 (P 0x564d) D),(P 0x545251),(B 0x706761605e5d5955504f4c4b 42 (P 0x56) D),(B 0x6d686563605c59504b4745 42 D D),(B 0x67978e75706b68615a595552514b4746434240 35 (P 0x49) (P 0x6a))]

theorem checkHp1_p9_17_71 : checkKAll (9) (97) 17 71 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 71)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_71 = true := by rfl

def hp1Cert_p9_17_72 : List CertTree :=
[(P 0x64633b),(P 0x565453514c),(B 0x636160514f 42 (P 0x5f5d5a55) D),(P 0x6561605f5d5a585554524f4e),(B 0x947d7a72706d605c5854524f4e 42 (P 0x55) D),(B 0xa35f54514f4d4c46 42 (P 0x6f6e64615d5c5a) D),(B 0xb5aa7c75706959473f3d3c36 42 (B 0x5a 21 (P 0x5540) (P 0x6b68615d56)) D)]

theorem checkHp1_p9_17_72 : checkKAll (9) (98) 17 72 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 72)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_72 = true := by rfl

def hp1Cert_p9_17_77 : List CertTree :=
[(B 0x615e5b53514c4a 42 (P 0x6c6250) D),(B 0x605f5e5d5b534f4c 42 (B 0x6c 50 D (X 0 LeafCert.inExtraK0)) D),(B 0x7c625b53514f4c4a 42 (P 0x5c5a) D),(P 0x706d68615f5e5a58535251),(B 0x5453514c4a41 42 (P 0x6e6c6b615d5bab625c5a) D)]

theorem checkHp1_p9_17_77 : checkKAll (9) (103) 17 77 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 77)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_77 = true := by rfl

def hp1Cert_p9_17_86 : List CertTree :=
[(P 0x6c685d5c5a5652514f4c4b),(B 0xa59d7570615a59524b4a43403c38 42 (P 0x643e) D),(P 0x5452514f4b4a464342),(P 0x5e5b5a59),(B 0x7c6d9d7561605a595552514f4b4a464342403c38 35 D (P 0x64)),(B 0x7b78706c5a59564f4a4341403c3836 42 (P 0x5c543e) D)]

theorem checkHp1_p9_17_86 : checkKAll (9) (112) 17 86 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 86)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_86 = true := by rfl

def hp1Cert_p9_17_87 : List CertTree :=
[(P 0x685c5a584a49),(P 0x6c63615d5a5452514c4b),(P 0x5d5a),(P 0x787468615d5a5955),(B 0x605d5a5452514e4c 42 (P 0x50) D),(P 0x69625d5a55534e),(B 0x5d5a4e4c4b4945 21 (P 0x685955544746) (P 0x746559564a46))]

theorem checkHp1_p9_17_87 : checkKAll (9) (113) 17 87 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 87)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 87)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 87)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_87 = true := by rfl

def hp1Cert_p9_17_96 : List CertTree :=
[(P 0x706665615c565251504c4b4948454342),(P 0x5652514c4b),(P 0x5b5452514c4b),(P 0x5855545251504f4b49484342403c39),(P 0x666358524f4c4b494846),(P 0x4e4b48434240),(B 0x78756f666052514b494843403c39 65 (P 0x5856543d) (P 0x6c67544e)),(P 0x625f5e585251),(P 0x7775665c52514b4a484342403c392e)]

theorem checkHp1_p9_17_96 : checkKAll (9) (122) 17 96 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 96)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 96)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 96)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_96 = true := by rfl

def hp1Cert_p9_17_107 : List CertTree :=
[(P 0x68504d4b494746444342),(B 0x504f4b47413c373433 42 (B 0xa7977a655c5635 50 (P 0x55) (P 0x3d)) D),(B 0x7a6556504f4b494743423c37 57 (P 0x4e44) (P 0x6c6244)),(B 0x705e59504f4b4a49474342413c3a3733 42 (P 0x35) D)]

theorem checkHp1_p9_17_107 : checkKAll (9) (133) 17 107 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 107)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_107 = true := by rfl

def hp1Cert_p9_17_110 : List CertTree :=
[(P 0x5d53504d4c4a4946444342),(P 0x5a5955534d4c4b4a46),(B 0x4d4c4b464443423e3d3c 42 (B 0x655641 50 (P 0x6c6a) (P 0x736a)) D),(B 0x65564d4c4b46444342 65 (P 0x55) (P 0x8f7b7155)),(P 0x534d4c),(B 0xbe4c4b47464342403e3c 21 (P 0x4a3b) (B 0x554d41 42 (P 0x6250) D))]

theorem checkHp1_p9_17_110 : checkKAll (9) (136) 17 110 (Nat.land 0x480100c021820204040844220024 (rangeMask 17 110)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_17_110 = true := by rfl

def hp0Cert_p9_17 : List (List CertTree) := [hp1Cert_p9_17_42,hp1Cert_p9_17_50,hp1Cert_p9_17_57,hp1Cert_p9_17_65,hp1Cert_p9_17_71,hp1Cert_p9_17_72,hp1Cert_p9_17_77,hp1Cert_p9_17_86,hp1Cert_p9_17_87,hp1Cert_p9_17_96,hp1Cert_p9_17_107,hp1Cert_p9_17_110]

theorem checkHp0_p9_17 : checkHp0Cert (9) 0x480100c021820204040844220024 17 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [21,26,30,35,42,50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_17 = true := by
  unfold hp0Cert_p9_17
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_17_110 ?_
  rfl

def hp1Cert_p9_21_50 : List CertTree :=
[]

theorem checkHp1_p9_21_50 : checkKAll (9) (80) 21 50 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 50)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 50)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 50)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_50 = true := by rfl

def hp1Cert_p9_21_65 : List CertTree :=
[(P 0x5d5c),(P 0x6b6763615f5e58)]

theorem checkHp1_p9_21_65 : checkKAll (9) (95) 21 65 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 65)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 65)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 65)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_65 = true := by rfl

def hp1Cert_p9_21_71 : List CertTree :=
[(P 0x726a65615e5c595654524f4d),(P 0x7874716b6765615e5c59524f4c4a4946434140)]

theorem checkHp1_p9_21_71 : checkKAll (9) (101) 21 71 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 71)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 71)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 71)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_71 = true := by rfl

def hp1Cert_p9_21_72 : List CertTree :=
[]

theorem checkHp1_p9_21_72 : checkKAll (9) (102) 21 72 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 72)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (peelOutside (102) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_72 = true := by rfl

def hp1Cert_p9_21_77 : List CertTree :=
[(P 0x6864625e5c5a58565553504f4d),(P 0xb5897d7b7a77716e6b68625f5e5c53504f47403d3b),(P 0x7775746e6b6865625f5c56534d4640)]

theorem checkHp1_p9_21_77 : checkKAll (9) (107) 21 77 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 77)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 77)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 77)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_77 = true := by rfl

def hp1Cert_p9_21_86 : List CertTree :=
[(P 0x6b63615c5b5a5655545250),(P 0x64),(P 0x655f5c5b5a5956504f4d4a4746),(B 0x9678746d615e5c5956524c4a4640 42 (P 0x6b) D)]

theorem checkHp1_p9_21_86 : checkKAll (9) (116) 21 86 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 86)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 86)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 86)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_86 = true := by rfl

def hp1Cert_p9_21_87 : List CertTree :=
[(B 0x5d5c58 42 D D)]

theorem checkHp1_p9_21_87 : checkKAll (9) (117) 21 87 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 87)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_87 = true := by rfl

def hp1Cert_p9_21_96 : List CertTree :=
[(P 0x6b66615c5a565452504d4c4b484746),(P 0x5b56),(P 0x665b565452504f4d4c4b)]

theorem checkHp1_p9_21_96 : checkKAll (9) (126) 21 96 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 96)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (peelOutside (126) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_96 = true := by rfl

def hp1Cert_p9_21_107 : List CertTree :=
[(P 0x554b4a4947),(B 0x6c5d50 42 D D)]

theorem checkHp1_p9_21_107 : checkKAll (9) (137) 21 107 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 107)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 107)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 107)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_107 = true := by rfl

def hp1Cert_p9_21_110 : List CertTree :=
[(P 0x5c5352504d4c4b4a47),(P 0x5350),(P 0x6b5653504d),(P 0x5350),(B 0x5f53504d4a49474441403e3d3b 71 (P 0x6156) (B 0x68 87 (P 0x6958) (B 0x58 26 (P 0x46) (P 0x5b4c))))]

theorem checkHp1_p9_21_110 : checkKAll (9) (140) 21 110 (Nat.land 0x480100c021820204040844220024 (rangeMask 21 110)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 110)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 110)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_21_110 = true := by rfl

def hp0Cert_p9_21 : List (List CertTree) := [hp1Cert_p9_21_50,hp1Cert_p9_21_65,hp1Cert_p9_21_71,hp1Cert_p9_21_72,hp1Cert_p9_21_77,hp1Cert_p9_21_86,hp1Cert_p9_21_87,hp1Cert_p9_21_96,hp1Cert_p9_21_107,hp1Cert_p9_21_110]

theorem checkHp0_p9_21 : checkHp0Cert (9) 0x480100c021820204040844220024 21 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [26,30,35,42,50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_21 = true := by
  unfold hp0Cert_p9_21
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_50 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_21_110 ?_
  rfl

def hp1Cert_p9_26_42 : List CertTree :=
[]

theorem checkHp1_p9_26_42 : checkKAll (9) (77) 26 42 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 42)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_42 = true := by rfl

def hp1Cert_p9_26_50 : List CertTree :=
[(P 0x6c6766656463625d5c5b5a5855)]

theorem checkHp1_p9_26_50 : checkKAll (9) (85) 26 50 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 50)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_50 = true := by rfl

def hp1Cert_p9_26_57 : List CertTree :=
[(P 0x5351),(P 0x736d6c6a6766656461605e5d5b5a),(P 0x7c7a7473706f6d69676663605e5d52514f4e)]

theorem checkHp1_p9_26_57 : checkKAll (9) (92) 26 57 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 57)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 57)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 57)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_57 = true := by rfl

def hp1Cert_p9_26_65 : List CertTree :=
[(P 0x746766656463615f5d5a585655544f),(P 0x7370696766635f5e5a584f),(B 0x7c747372706b696766615f58564f4e4b4946 42 (P 0x544d) D)]

theorem checkHp1_p9_26_65 : checkKAll (9) (100) 26 65 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 65)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_65 = true := by rfl

def hp1Cert_p9_26_71 : List CertTree :=
[(P 0x6966),(P 0x5d5b5a595452),(P 0x5c5954504f4e),(B 0x7370696663615a5954524f4b49474645 42 (P 0x716c50) D)]

theorem checkHp1_p9_26_71 : checkKAll (9) (106) 26 71 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 71)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_71 = true := by rfl

def hp1Cert_p9_26_72 : List CertTree :=
[(P 0x4442),(P 0x5c5b5a585655514f4e),(P 0x7470696663615d5b554f4e4645),(B 0x7c74696861605d59514f4e474645423f 30 (P 0x4140) (P 0x655040))]

theorem checkHp1_p9_26_72 : checkKAll (9) (107) 26 72 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 72)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_72 = true := by rfl

def hp1Cert_p9_26_77 : List CertTree :=
[(B 0x989478706e69625f5b5a595452504c4b45 42 (P 0x60) D),(B 0x7c8c7d78656362615e5b5a585453524d4b4a 57 (P 0x45) (B 0 50 (X 0x49 LeafCert.inExtraK0) (X 0x49 LeafCert.inExtraK0))),(B 0x786362615f5e5b5a534b4a403c 42 (B 0x7c706f65544d413e 57 (P 0x45) (B 0 50 (X 0x49 LeafCert.inExtraK0) (X 0x49 LeafCert.inExtraK0))) D),(B 0x7c78746e6d6665615f534f4a47403c3a 42 (P 0x41) D),(P 0x998e7b786c66635f5e5d534e4c4a4541403f3d3c3736)]

theorem checkHp1_p9_26_77 : checkKAll (9) (112) 26 77 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 77)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 77)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 77)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_77 = true := by rfl

def hp1Cert_p9_26_86 : List CertTree :=
[(P 0x69665e5c5b5a59),(P 0x745fab967d7a706362615b5a5954524b4a43413e3c),(B 0xa0787469615c59544a453c3837 42 (P 0x7c7b7a706d6252434135) D),(B 0x60aa785e5d5956534f4e4a4541403f3c3836 42 (P 0x3e) D)]

theorem checkHp1_p9_26_86 : checkKAll (9) (121) 26 86 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 86)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_86 = true := by rfl

def hp1Cert_p9_26_87 : List CertTree :=
[(B 0xa06d9c7c695d59565453504f4e4a403f 50 (P 0x4b) (P 0x956c58)),(P 0x747065615b5a58565251504f4b49434240),(B 0xa7a3988f7b767267665a554e4c4b494240 42 (P 0x65) D),(P 0x6c5e5d5b58555452),(P 0x757069665a4e494240),(B 0x8978756c66645d5b55544f4e4c46 57 (P 0x615e51) (P 0x7c6e51)),(B 0x706966534a4033 42 (B 0x656241 71 (P 0x4d4c3f37) (B 0x7c6f6a63615e5b5a4b43 57 D (B 0 72 D (B 0 50 (B 0x3f 65 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)) (B 0x3f 65 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)))))) D),(B 0x7d6f6966615b5a52514b494241343331302e2d 42 (P 0x6538) D)]

theorem checkHp1_p9_26_87 : checkKAll (9) (122) 26 87 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 87)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 87)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 87)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_87 = true := by rfl

def hp1Cert_p9_26_96 : List CertTree :=
[(P 0x66605f5a585654535250),(B 0x756f666160524c4b48453e3d39 71 (P 0x40) (P 0x6d6b625f50)),(P 0x77756661605a59524c4b4a4845393836)]

theorem checkHp1_p9_26_96 : checkKAll (9) (131) 26 96 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 96)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 96)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 96)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_96 = true := by rfl

def hp1Cert_p9_26_107 : List CertTree :=
[(P 0x695ab0aca7a3a29d66534947464544),(P 0x5a5652),(P 0x7566605a54524f4c)]

theorem checkHp1_p9_26_107 : checkKAll (9) (142) 26 107 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 107)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_107 = true := by rfl

def hp1Cert_p9_26_110 : List CertTree :=
[(B 0x5a565352504c4a464544 42 (P 0x4d) D),(P 0x5a5653524f),(B 0x69605a5453524f4c 42 (P 0x4d) D),(B 0x524c49474645 96 (P 0x756966605a544b) (B 0xa8665b5a4f4b 42 (P 0x4d) D))]

theorem checkHp1_p9_26_110 : checkKAll (9) (145) 26 110 (Nat.land 0x480100c021820204040844220024 (rangeMask 26 110)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_26_110 = true := by rfl

def hp0Cert_p9_26 : List (List CertTree) := [hp1Cert_p9_26_42,hp1Cert_p9_26_50,hp1Cert_p9_26_57,hp1Cert_p9_26_65,hp1Cert_p9_26_71,hp1Cert_p9_26_72,hp1Cert_p9_26_77,hp1Cert_p9_26_86,hp1Cert_p9_26_87,hp1Cert_p9_26_96,hp1Cert_p9_26_107,hp1Cert_p9_26_110]

theorem checkHp0_p9_26 : checkHp0Cert (9) 0x480100c021820204040844220024 26 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [30,35,42,50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_26 = true := by
  unfold hp0Cert_p9_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_26_110 ?_
  rfl

def hp0Cert_p9_30 : List (List CertTree) :=
[[],[(P 0x6f6a65605e5b59)],[(P 0x9b8f8c7d7b7a716e6b6968655f5e56534f4a494744),(P 0x7d7aa39a6e6b686766655e534f4a494746444140)],[],[(P 0x706c63625f5e5d5b5956504f4e49),(P 0x7d7a716564625f5e),(B 0x749d96756e6d625f564c47444140 35 (P 0x6742) (B 0x78ac7d6761 50 (P 0x58) (B 0x58 65 (B 0x49 42 (P 0x43) D) (P 0x6c49)))),(P 0x4b49)],[(P 0x6a635f)],[(P 0x75726f635e5d5b595856545351504f4a44423f),(P 0x6663625f5e5d5b5958565451504f4e454442),(P 0x695f5b)],[(P 0x6f605a5856),(P 0x5e),(P 0x605e5a)],[(P 0x9d6f5655534e4a),(B 0x5c5b56555343413d3a 57 (P 0x59) (P 0x9d71)),(P 0x7569615e5a56555453)],[(B 0x565352504e4c4a49 42 (P 0x6f5f4d) D),(B 0x5653504d4a494441403d3a 86 (P 0x7c8b7465594f4c43) (B 0x5943 71 (P 0x5e52) (P 0x6f6b655fac9f5e))),(B 0xafa97756534a4741403e3d31 86 D (B 0x655e 42 (P 0x504d) D))]]

theorem checkHp0_p9_30 : checkHp0Cert (9) 0x480100c021820204040844220024 30 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [35,42,50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_30 = true := by rfl

def hp1Cert_p9_35_42 : List CertTree :=
[]

theorem checkHp1_p9_35_42 : checkKAll (9) (86) 35 42 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 42)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_42 = true := by rfl

def hp1Cert_p9_35_50 : List CertTree :=
[(K 0x7d6f6e6c6b67656463615f5e5d)]

theorem checkHp1_p9_35_50 : checkKAll (9) (94) 35 50 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 50)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_50 = true := by rfl

def hp1Cert_p9_35_57 : List CertTree :=
[(P 0x7a7673726f6c6b6a6765605e5c5b5a58)]

theorem checkHp1_p9_35_57 : checkKAll (9) (101) 35 57 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 57)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_57 = true := by rfl

def hp1Cert_p9_35_65 : List CertTree :=
[(B 0x8f887b7a716a635f5e58565452504f 57 (B 0x6e67604e 50 (P 0x5c) (X 0 LeafCert.inExtraK0)) (B 0x6f5d4e 50 (X 0x67 LeafCert.inExtraK0) (P 0x6e67)))]

theorem checkHp1_p9_35_65 : checkKAll (9) (109) 35 65 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 65)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_65 = true := by rfl

def hp1Cert_p9_35_71 : List CertTree :=
[(P 0x6c),(B 0x9a98927c7874706b68594f4e49474340 42 (P 0x3e) D)]

theorem checkHp1_p9_35_71 : checkKAll (9) (115) 35 71 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 71)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_71 = true := by rfl

def hp1Cert_p9_35_72 : List CertTree :=
[(P 0x6c5c5b5856),(B 0x7a78726f6a676361605e5d5b58514f4e 42 D D),(B 0x7a7472706f6a6763605e5d5b58514f4e 42 D D),(B 0x746763605b59585150 42 (P 0x56) D)]

theorem checkHp1_p9_35_72 : checkKAll (9) (116) 35 72 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 72)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_72 = true := by rfl

def hp1Cert_p9_35_77 : List CertTree :=
[(B 0x7870696563625e5b54534c4a45 50 (P 0x7c746d6c6a5c) (P 0x7d6d6c6b5c49)),(B 0x7c7874706e68655e534a3c3a 42 (P 0x4d3e38) D),(B 0x62a09b7866635e53514e4a494542413f 42 (P 0x50) D)]

theorem checkHp1_p9_35_77 : checkKAll (9) (121) 35 77 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 77)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_77 = true := by rfl

def hp1Cert_p9_35_86 : List CertTree :=
[(B 0x655e5b595854524a494543413d3c3a 65 (P 0x7c715d4d) (B 0x71 72 (P 0x633f) (B 0 50 (B 0x9f8f7b 57 (P 0x644e) (B 0x5d4e 71 D (X 0 (LeafCert.inLossNotExtra [14] [(65,[(-14,-1)])] [65] [[(14,1),(21,1),(29,1),(65,2),(72,1),(80,1),(116,1)]])))) (B 0x6c5c 71 (P 0x40) (B 0x5d40 57 (P 0x47) (X 0x554e (LeafCert.inLossNotExtra [14] [(65,[(-14,-1)])] [65] [[(14,1),(21,1),(65,2),(72,1),(116,1)]])))))))]

theorem checkHp1_p9_35_86 : checkKAll (9) (130) 35 86 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 86)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_86 = true := by rfl

def hp1Cert_p9_35_87 : List CertTree :=
[(B 0x6f695143423e3c 77 (P 0x5e5d5a534a3a) (B 0xa062493a 71 (P 0x78746d6b5f5d4740) (B 0x5f54504f40 57 (P 0x907a7372716a63) (B 0 72 (P 0x716c6b6a635d) (B 0x6b 65 (B 0x6a645d 50 D (P 0x63)) (B 0x98917a7146 50 (K 0x553f) (K 0x553f))))))),(B 0x6d695e5958514a4942413d3c3a33 42 (B 0x655b3e38 71 (P 0x7874) (B 0x917454 57 D (B 0 65 (P 0x4d) (B 0 72 D (B 0 50 (X 0x553f (LeafCert.inLossNotExtra [14] [(65,[(-22,1)])] [65] [[(14,1),(21,1),(29,1),(65,2),(66,1),(72,1),(80,1),(116,1),(117,1)]])) (X 0x553f (LeafCert.inLossNotExtra [14] [(65,[(-22,1)])] [65] [[(14,1),(21,1),(65,2),(66,1),(72,1),(116,1),(117,1)]]))))))) D)]

theorem checkHp1_p9_35_87 : checkKAll (9) (131) 35 87 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 87)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_87 = true := by rfl

def hp1Cert_p9_35_96 : List CertTree :=
[(P 0x7162605d)]

theorem checkHp1_p9_35_96 : checkKAll (9) (140) 35 96 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 96)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_96 = true := by rfl

def hp1Cert_p9_35_107 : List CertTree :=
[(B 0x5c56504e4746453c37 96 (P 0x71625b5a555439) (B 0x55544f40 87 (P 0x71625d5b42) (B 0x635d49 57 (P 0x9b716f44) (P 0x6f6244))))]

theorem checkHp1_p9_35_107 : checkKAll (9) (151) 35 107 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 107)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_107 = true := by rfl

def hp1Cert_p9_35_110 : List CertTree :=
[(B 0x56534e4d4c464544 77 (P 0xa7a69f706252) (B 0xa69f967162 71 (P 0x5e) (B 0 72 (P 0x60) (B 0 57 (B 0x5f50 50 (B 0 65 (B 0 86 (P 0x52) (B 0 87 (P 0x51) (B 0 96 (P 0x48) (K 0)))) (P 0x76)) (P 0x49)) (P 0x6f5f50))))),(B 0x53524f4e4c 42 (P 0x71624d) D)]

theorem checkHp1_p9_35_110 : checkKAll (9) (154) 35 110 (Nat.land 0x480100c021820204040844220024 (rangeMask 35 110)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (peelOutside (154) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_35_110 = true := by rfl

def hp0Cert_p9_35 : List (List CertTree) := [hp1Cert_p9_35_42,hp1Cert_p9_35_50,hp1Cert_p9_35_57,hp1Cert_p9_35_65,hp1Cert_p9_35_71,hp1Cert_p9_35_72,hp1Cert_p9_35_77,hp1Cert_p9_35_86,hp1Cert_p9_35_87,hp1Cert_p9_35_96,hp1Cert_p9_35_107,hp1Cert_p9_35_110]

theorem checkHp0_p9_35 : checkHp0Cert (9) 0x480100c021820204040844220024 35 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [42,50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_35 = true := by
  unfold hp0Cert_p9_35
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_35_110 ?_
  rfl

def hp1Cert_p9_42_50 : List CertTree :=
[]

theorem checkHp1_p9_42_50 : checkKAll (9) (101) 42 50 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 50)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_50 = true := by rfl

def hp1Cert_p9_42_57 : List CertTree :=
[(P 0x7a6f6c6b6765646362605f5e5d)]

theorem checkHp1_p9_42_57 : checkKAll (9) (108) 42 57 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (108) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_57 = true := by rfl

def hp1Cert_p9_42_65 : List CertTree :=
[(X 0x716e6c6a676564635f5e5d5c5b5856 (LeafCert.inExtraNotLoss 0x800101000000100020200000 1 [])),(P 0x6f6e6c6b6a6765635f5e5d5c5b5856)]

theorem checkHp1_p9_42_65 : checkKAll (9) (116) 42 65 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 65)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_65 = true := by rfl

def hp1Cert_p9_42_71 : List CertTree :=
[(P 0x73),(P 0x6c6b68646362615f),(P 0x8c7d7c7b7a7874716d6b685956554e4d494741403e)]

theorem checkHp1_p9_42_71 : checkKAll (9) (122) 42 71 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 71)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_71 = true := by rfl

def hp1Cert_p9_42_72 : List CertTree :=
[(P 0x746c)]

theorem checkHp1_p9_42_72 : checkKAll (9) (123) 42 72 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (123) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_72 = true := by rfl

def hp1Cert_p9_42_77 : List CertTree :=
[(B 0x9f7872706d6a6563625b54534f4c4a 57 (P 0x5d50) (P 0x746c6b50)),(P 0x605f5e5c5855534b4a49),(P 0x7271706e6563625e534f4e4d4c4a49),(P 0x60af7d7a78746e6d6b69686665625e53504f4d4a47413e),(P 0x6e6c4b4a)]

theorem checkHp1_p9_42_77 : checkKAll (9) (128) 42 77 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 77)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_77 = true := by rfl

def hp1Cert_p9_42_86 : List CertTree :=
[(B 0x746d65625f5952504c4b4a494341 72 (P 0x6a4e46) (B 0x46 65 (P 0x6c4d) (B 0x7b 71 (P 0x5e4f) (B 0x6c5c4f 57 (P 0x47) (K 0x6455))))),(P 0x6e6b6562605f5e5c5b595552),(P 0x716b6562605f5e5c5b595552),(P 0x5d5c59555452514c4a)]

theorem checkHp1_p9_42_86 : checkKAll (9) (137) 42 86 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 86)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_86 = true := by rfl

def hp1Cert_p9_42_87 : List CertTree :=
[(B 0x6f69635b565145434240 77 (P 0x65645a4941) (B 0x6258504941 57 (P 0x8f7372) (B 0x6c5c 71 (P 0x7864) (B 0 72 D (B 0x6b6a 65 (K 0x4e4d) (K 0x4e4d)))))),(B 0x727165645f5b58565451504e 57 (P 0x5c) (K 0x7a5c)),(P 0x695a5149454342),(B 0x968d7c6f69625b59514a454342413e3c 71 (P 0x78746d5e54) (B 0x9891745e54 65 D (B 0x4f 57 D (B 0 72 D (B 0 50 (K 0x5c3f) (K 0x5c3f))))))]

theorem checkHp1_p9_42_87 : checkKAll (9) (138) 42 87 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (138) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_87 = true := by rfl

def hp1Cert_p9_42_96 : List CertTree :=
[(P 0x7162615f5b5a56555452),(P 0x6762605f5c5b5a565552),(P 0x636261605c5b5a59524b4845)]

theorem checkHp1_p9_42_96 : checkKAll (9) (147) 42 96 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 96)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (peelOutside (147) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_96 = true := by rfl

def hp1Cert_p9_42_107 : List CertTree :=
[(B 0x5e5d5c565554504d47433e 96 (P 0x6240) (B 0x726a634f 65 (P 0x4c) (P 0x6e5f))),(B 0x7165645c5655504f4d 65 (P 0x634c) (B 0x6a5b4c 87 (P 0x5d49) (B 0x49 71 (P 0x52) (B 0 72 (B 0 77 (P 0x62) (P 0x53)) (P 0x67))))),(P 0x5f5c5b5655504d),(P 0x5d5c5b5655504f4d),(P 0x756661605c4b4947)]

theorem checkHp1_p9_42_107 : checkKAll (9) (158) 42 107 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 107)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 107)) (peelOutside (158) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 107)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_107 = true := by rfl

def hp1Cert_p9_42_110 : List CertTree :=
[(P 0x625d5856),(B 0xa0716b5c565352504d4c 77 (P 0x76625a) (B 0x62 72 (P 0x765f55) (B 0x7b5f 65 (B 0 71 (P 0x5e) (B 0 86 (P 0x59) (B 0 87 (P 0x58) (K 0)))) (P 0x67)))),(P 0x76725b),(P 0x6a),(P 0x5d5b56),(P 0x6f5b),(B 0x6963 57 D (P 0x5c)),(B 0x625e565352403d 57 (P 0x5c5b) (B 0x5f5c 50 (P 0x55) (B 0x58 71 (P 0x74) (P 0x6a))))]

theorem checkHp1_p9_42_110 : checkKAll (9) (161) 42 110 (Nat.land 0x480100c021820204040844220024 (rangeMask 42 110)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 110)) (peelOutside (161) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 110)) (9))))) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) hp1Cert_p9_42_110 = true := by rfl

def hp0Cert_p9_42 : List (List CertTree) := [hp1Cert_p9_42_50,hp1Cert_p9_42_57,hp1Cert_p9_42_65,hp1Cert_p9_42_71,hp1Cert_p9_42_72,hp1Cert_p9_42_77,hp1Cert_p9_42_86,hp1Cert_p9_42_87,hp1Cert_p9_42_96,hp1Cert_p9_42_107,hp1Cert_p9_42_110]

theorem checkHp0_p9_42 : checkHp0Cert (9) 0x480100c021820204040844220024 42 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [50,57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_42 = true := by
  unfold hp0Cert_p9_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p9_42_110 ?_
  rfl

def hp0Cert_p9_50 : List (List CertTree) :=
[]

theorem checkHp0_p9_50 : checkHp0Cert (9) 0x480100c021820204040844220024 50 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [57,65,71,72,77,86,87,96,107,110] hp0Cert_p9_50 = true := by rfl

def hp0Cert_p9_57 : List (List CertTree) :=
[]

theorem checkHp0_p9_57 : checkHp0Cert (9) 0x480100c021820204040844220024 57 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [65,71,72,77,86,87,96,107,110] hp0Cert_p9_57 = true := by rfl

def hp0Cert_p9_65 : List (List CertTree) :=
[]

theorem checkHp0_p9_65 : checkHp0Cert (9) 0x480100c021820204040844220024 65 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [71,72,77,86,87,96,107,110] hp0Cert_p9_65 = true := by rfl

def hp0Cert_p9_71 : List (List CertTree) :=
[]

theorem checkHp0_p9_71 : checkHp0Cert (9) 0x480100c021820204040844220024 71 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [72,77,86,87,96,107,110] hp0Cert_p9_71 = true := by rfl

def hp0Cert_p9_72 : List (List CertTree) :=
[]

theorem checkHp0_p9_72 : checkHp0Cert (9) 0x480100c021820204040844220024 72 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [77,86,87,96,107,110] hp0Cert_p9_72 = true := by rfl

def hp0Cert_p9_77 : List (List CertTree) :=
[]

theorem checkHp0_p9_77 : checkHp0Cert (9) 0x480100c021820204040844220024 77 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [86,87,96,107,110] hp0Cert_p9_77 = true := by rfl

def hp0Cert_p9_86 : List (List CertTree) :=
[]

theorem checkHp0_p9_86 : checkHp0Cert (9) 0x480100c021820204040844220024 86 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [87,96,107,110] hp0Cert_p9_86 = true := by rfl

def hp0Cert_p9_87 : List (List CertTree) :=
[]

theorem checkHp0_p9_87 : checkHp0Cert (9) 0x480100c021820204040844220024 87 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [96,107,110] hp0Cert_p9_87 = true := by rfl

def hp0Cert_p9_96 : List (List CertTree) :=
[]

theorem checkHp0_p9_96 : checkHp0Cert (9) 0x480100c021820204040844220024 96 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [107,110] hp0Cert_p9_96 = true := by rfl

def hp0Cert_p9_107 : List (List CertTree) :=
[]

theorem checkHp0_p9_107 : checkHp0Cert (9) 0x480100c021820204040844220024 107 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [110] hp0Cert_p9_107 = true := by rfl

def hp0Cert_p9_110 : List (List CertTree) :=
[]

theorem checkHp0_p9_110 : checkHp0Cert (9) 0x480100c021820204040844220024 110 (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) [] hp0Cert_p9_110 = true := by rfl

def treeCert_p9 : List (List (List CertTree)) := [hp0Cert_p9_2,hp0Cert_p9_5,hp0Cert_p9_17,hp0Cert_p9_21,hp0Cert_p9_26,hp0Cert_p9_30,hp0Cert_p9_35,hp0Cert_p9_42,hp0Cert_p9_50,hp0Cert_p9_57,hp0Cert_p9_65,hp0Cert_p9_71,hp0Cert_p9_72,hp0Cert_p9_77,hp0Cert_p9_86,hp0Cert_p9_87,hp0Cert_p9_96,hp0Cert_p9_107,hp0Cert_p9_110]

theorem checkTree_p9 : checkForSCert (9) (inExtraK0 (9)) (inExtra (9)) (inLoss (9)) treeCert_p9 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(9 : Int))) = 0x480100c021820204040844220024 := by rfl
  have hA : (Nat.land 0x480100c021820204040844220024 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x480100c021820204040844220024 = [2,5,17,21,26,30,35,42,50,57,65,71,72,77,86,87,96,107,110] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p9
  refine checkForSCertLoop_cons checkHp0_p9_2 ?_
  refine checkForSCertLoop_cons checkHp0_p9_5 ?_
  refine checkForSCertLoop_cons checkHp0_p9_17 ?_
  refine checkForSCertLoop_cons checkHp0_p9_21 ?_
  refine checkForSCertLoop_cons checkHp0_p9_26 ?_
  refine checkForSCertLoop_cons checkHp0_p9_30 ?_
  refine checkForSCertLoop_cons checkHp0_p9_35 ?_
  refine checkForSCertLoop_cons checkHp0_p9_42 ?_
  refine checkForSCertLoop_cons checkHp0_p9_50 ?_
  refine checkForSCertLoop_cons checkHp0_p9_57 ?_
  refine checkForSCertLoop_cons checkHp0_p9_65 ?_
  refine checkForSCertLoop_cons checkHp0_p9_71 ?_
  refine checkForSCertLoop_cons checkHp0_p9_72 ?_
  refine checkForSCertLoop_cons checkHp0_p9_77 ?_
  refine checkForSCertLoop_cons checkHp0_p9_86 ?_
  refine checkForSCertLoop_cons checkHp0_p9_87 ?_
  refine checkForSCertLoop_cons checkHp0_p9_96 ?_
  refine checkForSCertLoop_cons checkHp0_p9_107 ?_
  refine checkForSCertLoop_cons checkHp0_p9_110 ?_
  rfl

def hp1Cert_p11_0_15 : List CertTree :=
[]

theorem checkHp1_p11_0_15 : checkKAll (11) (26) 0 15 (Nat.land 0x209001200041040008001208001 (rangeMask 0 15)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (peelOutside (26) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_15 = true := by rfl

def hp1Cert_p11_0_21 : List CertTree :=
[]

theorem checkHp1_p11_0_21 : checkKAll (11) (32) 0 21 (Nat.land 0x209001200041040008001208001 (rangeMask 0 21)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (peelOutside (32) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_21 = true := by rfl

def hp1Cert_p11_0_24 : List CertTree :=
[(P 0x7572)]

theorem checkHp1_p11_0_24 : checkKAll (11) (35) 0 24 (Nat.land 0x209001200041040008001208001 (rangeMask 0 24)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_24 = true := by rfl

def hp1Cert_p11_0_39 : List CertTree :=
[]

theorem checkHp1_p11_0_39 : checkKAll (11) (50) 0 39 (Nat.land 0x209001200041040008001208001 (rangeMask 0 39)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_39 = true := by rfl

def hp1Cert_p11_0_54 : List CertTree :=
[(P 0x7875676361),(P 0x7875676361)]

theorem checkHp1_p11_0_54 : checkKAll (11) (65) 0 54 (Nat.land 0x209001200041040008001208001 (rangeMask 0 54)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_54 = true := by rfl

def hp1Cert_p11_0_60 : List CertTree :=
[(B 0x7b706c64615b585552 24 (P 0x63) (P 0x857e5a)),(P 0x69676361605d5b58),(P 0x7e6a665d5b),(P 0x69676361605d5b58),(B 0x5d5b58575552 24 (B 0x6963 15 (P 0x615a) (B 0x5a 21 D (B 0 39 D (X 0 LeafCert.inExtraK0)))) (P 0x709c966963))]

theorem checkHp1_p11_0_60 : checkKAll (11) (71) 0 60 (Nat.land 0x209001200041040008001208001 (rangeMask 0 60)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_60 = true := by rfl

def hp1Cert_p11_0_66 : List CertTree :=
[(P 0x615d5a5855524e4c),(B 0x675d5a585552 24 (P 0x54) (P 0x6966)),(P 0x66645d5855),(P 0x635a58),(B 0x67615e5d5855524c49 15 (P 0x6f645a4b) (P 0x736a645a4b)),(P 0x645e5b5a58)]

theorem checkHp1_p11_0_66 : checkKAll (11) (77) 0 66 (Nat.land 0x209001200041040008001208001 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_66 = true := by rfl

def hp1Cert_p11_0_81 : List CertTree :=
[(P 0x6f6a6764615b5855524f4e4c4946433d),(P 0x6a675b5855524f4e4b494643),(P 0x9693907b705b554f4e4b4946),(P 0x5855),(B 0x7875665b58554f4b49 15 (P 0x736f) (P 0x996f)),(P 0x6a67645b5855524f4e4b494643),(P 0x6f6a67645b5855524f4e4c4b4946433d)]

theorem checkHp1_p11_0_81 : checkKAll (11) (92) 0 81 (Nat.land 0x209001200041040008001208001 (rangeMask 0 81)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_81 = true := by rfl

def hp1Cert_p11_0_84 : List CertTree :=
[(B 0x64a0734e4943 21 (P 0x726d675e575248) (B 0x5e5748 66 (P 0x4c45) (B 0x75 24 (B 0 60 (B 0 39 (B 0 54 (P 0x789694706f) (X 0x6f LeafCert.inExtraK0)) (P 0x6967615a)) (P 0x58524b)) (B 0 60 (P 0x58524b) (B 0 39 (P 0x6967615a) (B 0 54 (P 0x78706f69) (P 0x7e787660))))))),(P 0x726d5e5754524e4c49),(P 0x5e5b585754524e4c),(B 0x5754 24 (P 0x8e8d7876) (P 0x8e787670)),(P 0x5e5b585754524e4c),(B 0x5e5755544e4c49 21 D (B 0x48 60 (B 0x5d 24 (P 0x4b) (B 0 54 (P 0x6963) (P 0x696351))) (P 0x645d))),(B 0x5b4e4b48464543423f 21 D (P 0x6ca9a6a3605e4f))]

theorem checkHp1_p11_0_84 : checkKAll (11) (95) 0 84 (Nat.land 0x209001200041040008001208001 (rangeMask 0 84)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_84 = true := by rfl

def hp1Cert_p11_0_96 : List CertTree :=
[(B 0x49403d3c3a3736342e2d 21 (P 0x514e4c30) (B 0xbbb8b5aca07b43 60 (P 0x52) (P 0x6052))),(B 0x67524e4c49 24 (P 0x4f4b) (P 0x93877b)),(P 0xb26a645b58524cc0b77b6d4f4e4943403c3a373634),(P 0x5b5a5855524e4c494843),(P 0x514c4948),(B 0x4e4943403c3a 60 (P 0x52513f) (P 0x5755b19d6a52)),(B 0x49403d3c3a3736342e2d 39 (P 0x6c6a5b58554cbab7ab99675e4b) (B 0x5e42 60 (P 0x524c3f) (P 0xaba29c6fb8a66c))),(B 0x403c3a37342e2d28 21 (P 0x7b67514e4c49484530) (B 0x43 60 (B 0x4e3f 15 (P 0x736f6c605149484542) (B 0x5eae7349 24 (P 0x6f6a67645b5855524c46) (P 0xb2a8a5a299968d7b6d52))) (B 0x4e3f 24 (P 0x767267645a584c49c0b7b2ab6d5e4f) (B 0x33 81 (P 0x946f6c60575451484542) (B 0x5b36 15 (B 0x6d6c5e5249463d2a 39 (P 0x42) (P 0x786755)) (P 0x5aa96fb1a6a5997b4b49483d2a))))))]

theorem checkHp1_p11_0_96 : checkKAll (11) (107) 0 96 (Nat.land 0x209001200041040008001208001 (rangeMask 0 96)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 96)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 96)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_96 = true := by rfl

def hp1Cert_p11_0_99 : List CertTree :=
[(B 0x4e433d3a3734 21 (P 0x57554fbbb4b1ab7b674839) (B 0x524939 24 (P 0xb2aeac9f99916d4c3c) (B 0xa673644f4c3c 66 (P 0x67665842) (B 0 81 (P 0x36) (B 0 54 (B 0x7651 39 (B 0 60 (X 0 LeafCert.inExtraK0) (P 0x5a4b)) (B 0 60 (P 0x5a4b) (P 0x675a))) (B 0x96765851 39 (P 0x5a) (B 0 60 (P 0x4b) (P 0x60)))))))),(B 0x4f4e3d3a393734 24 (P 0xcab2a97c7b45) (B 0x7c52bab4a87b 15 (P 0x675748423c) (P 0x6a6766615833))),(B 0x4f4e493d3a373634 66 (P 0x7e757061bab5a85e5d45) (P 0x666152bab2b15554453c)),(P 0x6a695b5a574f4c4b4945),(P 0x524f49),(P 0xa57e70695b5a4f4c4b4945),(B 0xab5e5d554f4e49453d 15 (P 0x6454) (B 0x54 54 (P 0x51) (P 0x766a))),(B 0xa55bba4f4e49463d3a3736342e 21 (B 0x523930 15 D (B 0x6a675e554b 24 (P 0x33) (B 0 39 (B 0 54 (P 0x48) (B 0 60 (B 0 66 D (K 0)) (P 0x42))) (P 0x54)))) (P 0x6ca89675706a61523930)),(B 0x4e433d3a3734 21 (P 0x615e5857554fbbb5b4b17b5239) (B 0x524939 66 (P 0xb8b2ac9f97675842) (B 0x64554fb1665e 24 (P 0x4b3c) (B 0 81 (P 0x36) (B 0 54 (B 0x7651 39 (B 0 60 (P 0x6760) (P 0x5a4b)) (B 0 60 (P 0x5a4b) (P 0x675a))) (B 0x96765851 39 (P 0x69) (B 0 60 (P 0x4b) (P 0x60)))))))),(B 0x4e403d3c3a3937 66 (P 0x5755524f4c4943) (P 0x63575451bbb8b5b26455))]

theorem checkHp1_p11_0_99 : checkKAll (11) (110) 0 99 (Nat.land 0x209001200041040008001208001 (rangeMask 0 99)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 99)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_99 = true := by rfl

def hp1Cert_p11_0_105 : List CertTree :=
[(B 0x4e3f37 84 (B 0x6c493d 21 (P 0x6d67574c43) (P 0xaba59f7b6766574b48)) (B 0x6c 21 (P 0x6766615e574c4b49483d) (B 0x57493a 54 (P 0xbba59d8b7c7566645143) (B 0 66 (B 0xa56752c0ba5142 39 (P 0x4b) (P 0x7572)) (B 0 39 (P 0xa59d9a938e7572675542) (B 0xc1a57567 60 (B 0x52ba51bb6f 24 (P 0x4b) (B 0 81 (P 0x45) (P 0x614b))) (P 0x614bbb5251ba60))))))),(P 0x665e5857524e4c4948),(P 0x55544f4e4946453f),(P 0x6f635a544f4e4946453f),(P 0x665e5857524e4c4948),(B 0xc6c15d4e45403f363330 24 (P 0x4642) (B 0x54 39 (P 0x6355) (B 0x63 21 (P 0x58524c49433d) (B 0x49 84 (P 0x48433d) (B 0x57 54 (P 0x6458) (P 0x6658)))))),(B 0x4e3f3a3934 96 (P 0x6c635d544b4845403c36) (B 0x5d37 21 (B 0x48 84 (B 0 15 (B 0x423d 24 (P 0xb2a66d66615e4f4c) (B 0 81 (P 0x5a5854524f3c) (B 0xb4665e4f46 54 (P 0x603c) (B 0 66 (P 0x723c) (B 0 39 (P 0x63) (B 0 60 (P 0x695a) (X 0 (LeafCert.neither [44,29] [(51,[(-61,-1)])] [44,29] [[(44,1),(51,1),(59,1),(65,1),(66,1),(72,1)],[(29,1),(50,1),(51,-1),(59,-1),(65,-1),(72,-1),(81,1),(87,1)]] 0x1060808100000000000 1 [(-61,-3)])))))))) (P 0x605e585752514f433d3c)) (P 0x52514fbab4b17b6657)) (P 0x615e584f49c0baab665748)))]

theorem checkHp1_p11_0_105 : checkKAll (11) (116) 0 105 (Nat.land 0x209001200041040008001208001 (rangeMask 0 105)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_0_105 = true := by rfl

def hp0Cert_p11_0 : List (List CertTree) := [hp1Cert_p11_0_15,hp1Cert_p11_0_21,hp1Cert_p11_0_24,hp1Cert_p11_0_39,hp1Cert_p11_0_54,hp1Cert_p11_0_60,hp1Cert_p11_0_66,hp1Cert_p11_0_81,hp1Cert_p11_0_84,hp1Cert_p11_0_96,hp1Cert_p11_0_99,hp1Cert_p11_0_105]

theorem checkHp0_p11_0 : checkHp0Cert (11) 0x209001200041040008001208001 0 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [15,21,24,39,54,60,66,81,84,96,99,105] hp0Cert_p11_0 = true := by
  unfold hp0Cert_p11_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_0_105 ?_
  rfl

def hp1Cert_p11_15_21 : List CertTree :=
[]

theorem checkHp1_p11_15_21 : checkKAll (11) (47) 15 21 (Nat.land 0x209001200041040008001208001 (rangeMask 15 21)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_21 = true := by rfl

def hp1Cert_p11_15_24 : List CertTree :=
[(P 0x787675)]

theorem checkHp1_p11_15_24 : checkKAll (11) (50) 15 24 (Nat.land 0x209001200041040008001208001 (rangeMask 15 24)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_24 = true := by rfl

def hp1Cert_p11_15_39 : List CertTree :=
[(P 0x75706764),(P 0x7572)]

theorem checkHp1_p11_15_39 : checkKAll (11) (65) 15 39 (Nat.land 0x209001200041040008001208001 (rangeMask 15 39)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_39 = true := by rfl

def hp1Cert_p11_15_54 : List CertTree :=
[(P 0x706d6c67),(P 0x75736c6a6463),(P 0x706f696766646361)]

theorem checkHp1_p11_15_54 : checkKAll (11) (80) 15 54 (Nat.land 0x209001200041040008001208001 (rangeMask 15 54)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_54 = true := by rfl

def hp1Cert_p11_15_60 : List CertTree :=
[(B 0x877e7c73706a6764615b5852514e49 24 (P 0x664b) (P 0x69604b)),(B 0x645d5b54524e 21 (P 0x706d676663615851) (P 0x7c766d696663615851)),(P 0x706f696764),(P 0x8b877c7b73706a6764615b5852514e49)]

theorem checkHp1_p11_15_60 : checkKAll (11) (86) 15 60 (Nat.land 0x209001200041040008001208001 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_60 = true := by rfl

def hp1Cert_p11_15_66 : List CertTree :=
[(B 0xac7b7876706d6a6764615e5855524c4943 39 (P 0x5754) (P 0x756f54)),(B 0x554c49 21 (P 0x7e787675706d6c6a6764615e5852) (P 0x757263a6a3a09d977b6d6c6a5e524b)),(P 0x908d7e7875726764585755),(P 0x7b736158554c4b49),(B 0x7b787673706d6a6764615e5855524c4943 39 (P 0x57) (P 0x755a))]

theorem checkHp1_p11_15_66 : checkKAll (11) (92) 15 66 (Nat.land 0x209001200041040008001208001 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_66 = true := by rfl

def hp1Cert_p11_15_81 : List CertTree :=
[(B 0x7b67585752514c4946433d 66 D (B 0x4542 39 (P 0x63615e5d) (P 0x64615e5d4b))),(B 0x7b4f49433d3c3634 39 (P 0x5451bbb5916d675e4b46) (B 0x674b 60 (P 0x6f6a63a3a29f91735d525148453f) (B 0x766c5b575248 54 (P 0x7875736a636058514e) (B 0xa8a0756a635a585145 66 D (K 0))))),(B 0x72635e5d5b5857555452514c 54 D (K 0)),(P 0x6361605b5a585754514f4e4c4b494846),(B 0xa56f695b575452514f49 39 (P 0x737061605e5d) (P 0x70605e5d4b)),(P 0x78706963a9a6a37b615e5b4f4c4946433d3c)]

theorem checkHp1_p11_15_81 : checkKAll (11) (107) 15 81 (Nat.land 0x209001200041040008001208001 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_81 = true := by rfl

def hp1Cert_p11_15_84 : List CertTree :=
[(B 0xb1524f4946433d393736 24 (P 0x6c6664615e5b585533) (B 0x6d67615b4b33 54 (P 0x6966645e584e) (B 0 60 (B 0x7c76696664605e58 39 (B 0 66 (K 0) (P 0x3c)) (P 0x57)) (P 0xa56660a9a3766948)))),(B 0x6758524946433d3a3736 54 (P 0x75736f6d6160575148) (B 0x61 60 (B 0x73644c 66 (P 0x6d665e5d5b55) (P 0x9d78766d6a665e453c)) (B 0x7c766d645e5b55b1736c 39 (P 0x42) (P 0x786f5a574b)))),(P 0x635e5d5b585754524c4b49464543),(P 0x6766615e58544c49),(P 0x6d67615e5d5b585754524c4b49464543),(B 0x6d67615e5b5855524c4945433d 39 (P 0x7c767572706a64) (P 0xa68e7554)),(B 0x46433d3a 60 (P 0x73645d4e) (B 0x6c5d 66 (P 0x7b7673706d6764615e5b58524f49) (B 0x48 21 (B 0xa57b664942 24 (P 0x7e67a664524f3c) (P 0x645e5a4c3c)) (B 0x58575452514b4939 24 (P 0x615b5a4c) (P 0x7264635a4f)))))]

theorem checkHp1_p11_15_84 : checkKAll (11) (110) 15 84 (Nat.land 0x209001200041040008001208001 (rangeMask 15 84)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_84 = true := by rfl

def hp1Cert_p11_15_96 : List CertTree :=
[(B 0x493d373425 81 (B 0x2d 84 (P 0x6d6c665e) (P 0x5a5857)) (B 0 84 (B 0xd330 54 (B 0xbbac6758574e 24 (B 0xab66605a54484640 39 D (P 0x4f)) (P 0x97938b736d5e524c4640)) (B 0 24 (B 0x464027 66 (P 0x6664615e5b5855514f4c45433c) (B 0x58a96d6751453c 39 (P 0x5d554f4c4336) (P 0x726663605e5d5536))) (B 0x675e4c46454027 60 (P 0x8e877b736c646052) (B 0x66b5a5996c4b 39 (P 0xa97c5d5b5736) (B 0x7ca0635b4f36 66 (P 0x55) (P 0x6a)))))) (B 0xaba2615e4f4cbdb77b675843302a 39 (P 0x8778645736) (B 0x726d6436 60 (P 0x75706a60) (P 0x75706a60))))),(B 0x7b5249403d37342e 84 (P 0x6966635d585754514c4b484543422a) (B 0x675d584c433933 60 (P 0x736c666442) (P 0x66645baea86c4b42))),(B 0x6758524f4c4946433d3937 54 (P 0x5b54514b45) (P 0x8d887876726361)),(P 0x64635e585452514c4b494846),(P 0x6a676461605b5452514f4e4c494643),(P 0xac6a6764615d5a5855524f4c4943403d),(B 0x5b58524f4c49464543403d3c 66 (P 0x7e706c5a48) (P 0x73706f615a48)),(B 0xc17b6758524c4943403d372e 60 (P 0x6c64605d4e) (B 0 54 (P 0xb59c7c6d66646051) (B 0xa67c73666460 66 (P 0x5548) (P 0x6ab7765b4f4b48))))]

theorem checkHp1_p11_15_96 : checkKAll (11) (122) 15 96 (Nat.land 0x209001200041040008001208001 (rangeMask 15 96)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_96 = true := by rfl

def hp1Cert_p11_15_99 : List CertTree :=
[(B 0x5d433d3a 24 (B 0x4b484645 84 (P 0x60aeaba6a5977b6c67) (P 0x66636052aca3675857)) (B 0x52463c 84 (B 0xb44f4c 60 (P 0x7067615e58aca66d64) (P 0x7067615e58aca6996d6c)) (B 0x674842 66 (P 0x9f6d605a585451) (B 0 81 (B 0x45 39 (P 0x645e5b58514f4b49) (P 0x978b756963615b4b)) (B 0x635e58574f45 39 (P 0x5a4b49) (B 0xb472 54 (B 0x66 60 (P 0x5a) (X 0 LeafCert.inExtraK0)) (P 0x7066))))))),(B 0x5d524948 84 (P 0x6f6d645e554f4c46433d) (B 0x514342 66 (P 0x7c66645e554fc0b767) (B 0x66 39 (P 0x6d614bb7a6645e4f4c3d) (B 0x5e4b 54 (B 0x6146c091907c72 60 (P 0x69) (P 0x5a)) (B 0x6d 60 (P 0x706c6460) (B 0xa66c645a 81 (P 0x7e6a) (P 0x614f))))))),(P 0x5e5d52514f),(P 0x756f5d5a5752514f494846),(B 0xae7b5d5249484643 39 (P 0x907c7664614b) (B 0x6c644b 66 (P 0x6a665851) (B 0 81 (P 0x45) (B 0 54 (B 0 60 (P 0x766f6960) (P 0x67605a)) (B 0 60 (P 0x67605a) (P 0x78766f60)))))),(B 0x5d45423c39 81 (P 0x5a575451) (B 0 21 (B 0x4f4c49463a 84 (P 0x64605e5b58a667) (B 0xac615e5857 39 (B 0x5a 54 D (P 0x72)) (P 0x645a))) (B 0x4948 84 (P 0x67605e5857524f4c46) (B 0x60575143 24 (P 0x7e6dc054524b4640) (B 0x54524b46403d 54 (P 0x725e) (P 0x72635e))))))]

theorem checkHp1_p11_15_99 : checkKAll (11) (125) 15 99 (Nat.land 0x209001200041040008001208001 (rangeMask 15 99)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_99 = true := by rfl

def hp1Cert_p11_15_105 : List CertTree :=
[(B 0xbb5d483f 84 (B 0xb46058baac7b6c67 54 (P 0x6d66) (B 0xb27c 66 (P 0x6d) (P 0x6d))) (B 0xac58b26757 24 (P 0x5a5546) (B 0xbab45a 96 (P 0x524f40) (B 0x604c 39 (P 0x64) (B 0 81 (P 0x6a) (P 0x5e4f)))))),(B 0xbbb25445403f3c373330 21 (B 0xaba55b554f4c 81 D (P 0x63)) (B 0x5d514f4934 84 (P 0x5755524c3a) (B 0x665743 81 (P 0x46) (B 0x63 54 (B 0x61 66 (P 0x554c) (B 0x4c 39 D (B 0 60 (P 0x5b) (K 0)))) (P 0x7561))))),(B 0x3f 21 (P 0xaca6755d) (P 0x75675e5d5751494342)),(P 0x73),(B 0x7c 21 D (P 0x5751)),(B 0x3f 21 (P 0xaca6755d) (P 0x75675e5d5751494342)),(B 0xbaa0917b3f3a37 24 (P 0x52) (B 0x523c 21 (P 0x39) (B 0x67574c494842 54 (P 0x5a) (B 0 66 (P 0x45) (B 0xa5726f6d51 81 (B 0x63 39 (B 0 60 (K 0) (P 0x60)) (P 0x36)) (P 0x63)))))),(B 0xc6bbb25445403f3c3330 81 (P 0x695a51) (B 0x46 21 (B 0xaba5a25d4f4c 39 D (P 0x5a)) (B 0x514934 84 (P 0x6057524f4c3a) (P 0xa56c665743)))),(B 0xbb5748433f 84 (B 0xa09d7b6c67 54 (P 0x6d665e4f) (B 0 66 (P 0x514f4b) (P 0xa38e7c6d))) (P 0x5a58b2aca06c67))]

theorem checkHp1_p11_15_105 : checkKAll (11) (131) 15 105 (Nat.land 0x209001200041040008001208001 (rangeMask 15 105)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_15_105 = true := by rfl

def hp0Cert_p11_15 : List (List CertTree) := [hp1Cert_p11_15_21,hp1Cert_p11_15_24,hp1Cert_p11_15_39,hp1Cert_p11_15_54,hp1Cert_p11_15_60,hp1Cert_p11_15_66,hp1Cert_p11_15_81,hp1Cert_p11_15_84,hp1Cert_p11_15_96,hp1Cert_p11_15_99,hp1Cert_p11_15_105]

theorem checkHp0_p11_15 : checkHp0Cert (11) 0x209001200041040008001208001 15 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [21,24,39,54,60,66,81,84,96,99,105] hp0Cert_p11_15 = true := by
  unfold hp0Cert_p11_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_15_105 ?_
  rfl

def hp1Cert_p11_21_24 : List CertTree :=
[]

theorem checkHp1_p11_21_24 : checkKAll (11) (56) 21 24 (Nat.land 0x209001200041040008001208001 (rangeMask 21 24)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_24 = true := by rfl

def hp1Cert_p11_21_39 : List CertTree :=
[(P 0x72706f6d6c6a6966)]

theorem checkHp1_p11_21_39 : checkKAll (11) (71) 21 39 (Nat.land 0x209001200041040008001208001 (rangeMask 21 39)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_39 = true := by rfl

def hp1Cert_p11_21_54 : List CertTree :=
[(P 0x75706d6a6766615e5d57)]

theorem checkHp1_p11_21_54 : checkKAll (11) (86) 21 54 (Nat.land 0x209001200041040008001208001 (rangeMask 21 54)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_54 = true := by rfl

def hp1Cert_p11_21_60 : List CertTree :=
[(P 0x8b857c7b7675706d6a6766645e5b58574f4c),(P 0x6c6a5d5b),(P 0x8e7e7c787675706d6a6766645e5b514f4e4c4b49)]

theorem checkHp1_p11_21_60 : checkKAll (11) (92) 21 60 (Nat.land 0x209001200041040008001208001 (rangeMask 21 60)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_60 = true := by rfl

def hp1Cert_p11_21_66 : List CertTree :=
[(B 0x977b6a67615e5855524f49433d 60 (P 0xb5756d6c4b3f) (B 0x706c42 39 (P 0x574b) (B 0x7e7c756f6d694b 54 D (K 0)))),(P 0x887c7673706d6c6a67645e585755514f49)]

theorem checkHp1_p11_21_66 : checkKAll (11) (98) 21 66 (Nat.land 0x209001200041040008001208001 (rangeMask 21 66)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_66 = true := by rfl

def hp1Cert_p11_21_81 : List CertTree :=
[(P 0x7b6a67615e5b5855524f4c4946),(P 0x75706d6a615e5b5852514f4c),(P 0x6964605e5b5a58),(B 0x9f7c6d66605b5a5852 39 (P 0x6c54) (P 0x6f54))]

theorem checkHp1_p11_21_81 : checkKAll (11) (113) 21 81 (Nat.land 0x209001200041040008001208001 (rangeMask 21 81)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_81 = true := by rfl

def hp1Cert_p11_21_84 : List CertTree :=
[(B 0x67615e5b5855524f4c4946433f3d3936 60 (P 0x6c695a5748) (P 0x6c6a695a48)),(B 0x756a675d5855524f4c4943 54 D (P 0x7c72)),(B 0x7367584c49 24 (P 0x6660) (B 0x574f 39 D (P 0x63605e))),(B 0x756a675d5855524f4c4943 24 (P 0x57) (P 0x665e5b)),(B 0x675b58524f4c4946433f3936 60 (B 0x7e709f9c939076736457 39 D (P 0x4b)) (P 0x6f6963aca9a39d6c57))]

theorem checkHp1_p11_21_84 : checkKAll (11) (116) 21 84 (Nat.land 0x209001200041040008001208001 (rangeMask 21 84)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_84 = true := by rfl

def hp1Cert_p11_21_96 : List CertTree :=
[(B 0xab7b554c4943403d3a372b2a 84 (B 0x67605854513f30 60 (P 0x706c) (P 0x726f)) (B 0x675830 60 (B 0x61ae736c5a4b 66 (P 0x665e42) (P 0x69a29f6d6642)) (P 0x6c6966574b48))),(P 0x5d5857524f4c49433d3c3a37),(P 0x4e4c49),(P 0x6758575452514f4c4b49),(P 0x61585452514f4c4943),(B 0x675b58524f4c4943403c3a37 54 (P 0x4e) (P 0x6045)),(P 0xa39d7b6758524f4c4943403f3d3c37)]

theorem checkHp1_p11_21_96 : checkKAll (11) (128) 21 96 (Nat.land 0x209001200041040008001208001 (rangeMask 21 96)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 96)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_96 = true := by rfl

def hp1Cert_p11_21_99 : List CertTree :=
[(B 0xae7b55524943403d3c3a34302e 60 (P 0x76736c4e4b) (B 0x4b 81 (B 0xa669615a4839 54 D (B 0 66 (P 0x6f5e4c) (B 0 84 (B 0xac6d66 39 (K 0) (P 0x54)) (P 0x605851)))) (P 0x72706d9f976ab1a56967615a))),(B 0x60b2756764584943 24 (P 0x6c6a615e5b4c48) (P 0x6c6a615e5b544c45)),(B 0x675d5849 39 (P 0x9f9d8b7e7c756a645a) (B 0x69b1766360ac9f7e7c725a 24 (P 0x48) (B 0 60 (P 0x6c) (K 0)))),(B 0x675d5849 39 (P 0x977e7c756a645a) (P 0x52ac9f7e7c725a)),(B 0xb27567584943 24 (P 0x6c6a615e5b524f4c48) (P 0x6c6a615e5b54524f4c45)),(B 0x5d49433f3d3934 81 (B 0xa667 24 (B 0x5b584f4c48 39 (P 0x5436) (B 0x6a 60 (P 0x6d61605a) (B 0 54 (B 0 66 (P 0x9a908e8b7e7c) (P 0x907e7c72706f)) (B 0x60 66 (P 0x726f635145) (K 0xa99c7c6f))))) (B 0x4f4c48 39 (B 0x755b58 60 (P 0x6d605a) (B 0 66 (B 0 54 (P 0x636045) (X 0x7060 LeafCert.inExtraK0)) (P 0x60bb9f6d54))) (P 0x544b36))) (B 0 39 (B 0xb1675857 24 (B 0x6a5b4f48 60 (P 0x6d61605a) (B 0 54 (B 0x6160 66 (P 0x6d635145) (P 0x6d6354)) (B 0x60 66 (P 0xac9a908d72) (P 0x6d6345)))) (P 0x544b36)) (B 0 24 (P 0x6766605b5a545236) (B 0xb15b4f 66 (B 0x66b567585754 54 (P 0x6d60) (P 0x6dbbac9f6360)) (B 0x54 54 (P 0x6a6763605a585745) (P 0x67aca6a59f907c75726663)))))),(B 0xb5ae5d524b4936342a 84 (B 0x6760 81 (P 0x58575451) (B 0xb15b5857 39 (P 0x54) (P 0x5a))) (P 0x976761605851))]

theorem checkHp1_p11_21_99 : checkKAll (11) (131) 21 99 (Nat.land 0x209001200041040008001208001 (rangeMask 21 99)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_99 = true := by rfl

def hp1Cert_p11_21_105 : List CertTree :=
[(B 0x5a5754514b48 96 (B 0x52 99 (P 0x66605d4f) (P 0x63605d49)) (P 0x6963605d52)),(P 0x5a5251),(P 0x5e5a52514c4b49),(P 0x7b756766635a585752514c4b4948),(B 0x5d514f4c 39 (P 0x57) (P 0x5754)),(B 0x5d4f 84 (B 0xb49d97907b6c67 96 (P 0x514b) (P 0x514b)) (P 0x976c67))]

theorem checkHp1_p11_21_105 : checkKAll (11) (137) 21 105 (Nat.land 0x209001200041040008001208001 (rangeMask 21 105)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_21_105 = true := by rfl

def hp0Cert_p11_21 : List (List CertTree) := [hp1Cert_p11_21_24,hp1Cert_p11_21_39,hp1Cert_p11_21_54,hp1Cert_p11_21_60,hp1Cert_p11_21_66,hp1Cert_p11_21_81,hp1Cert_p11_21_84,hp1Cert_p11_21_96,hp1Cert_p11_21_99,hp1Cert_p11_21_105]

theorem checkHp0_p11_21 : checkHp0Cert (11) 0x209001200041040008001208001 21 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [24,39,54,60,66,81,84,96,99,105] hp0Cert_p11_21 = true := by
  unfold hp0Cert_p11_21
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_21_105 ?_
  rfl

def hp1Cert_p11_24_39 : List CertTree :=
[]

theorem checkHp1_p11_24_39 : checkKAll (11) (74) 24 39 (Nat.land 0x209001200041040008001208001 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_39 = true := by rfl

def hp1Cert_p11_24_54 : List CertTree :=
[]

theorem checkHp1_p11_24_54 : checkKAll (11) (89) 24 54 (Nat.land 0x209001200041040008001208001 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_54 = true := by rfl

def hp1Cert_p11_24_60 : List CertTree :=
[(P 0x6f6c6a676663605d5b)]

theorem checkHp1_p11_24_60 : checkKAll (11) (95) 24 60 (Nat.land 0x209001200041040008001208001 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_60 = true := by rfl

def hp1Cert_p11_24_66 : List CertTree :=
[(P 0x6f6967666461605b5a575552514c),(P 0xa38d7e7c7675736f6a6661605e5d585552514c),(B 0xa0917b73665e55524c4645 54 (P 0x6a585451) (P 0x7c7675))]

theorem checkHp1_p11_24_66 : checkKAll (11) (101) 24 66 (Nat.land 0x209001200041040008001208001 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_66 = true := by rfl

def hp1Cert_p11_24_81 : List CertTree :=
[(B 0x7b6d675e554f4c4645 54 (P 0x73726f60) (P 0x6f6a646361)),(P 0x64),(B 0x97736c524f 54 (P 0x64605b584e) (B 0 39 (P 0x7e78767270635d5a544c) (K 0x937e787672706f6357544c))),(B 0x7b67665e554f4c4645 54 (P 0x6460) (B 0x726361 60 (X 0x6a5b5a LeafCert.inExtraK0) (K 0x6f6a5b5a)))]

theorem checkHp1_p11_24_81 : checkKAll (11) (116) 24 81 (Nat.land 0x209001200041040008001208001 (rangeMask 24 81)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_81 = true := by rfl

def hp1Cert_p11_24_84 : List CertTree :=
[(B 0x7b76706d6a67615e5b5855524f4c464342403c3a 54 (B 0x9a72 66 (P 0x5d4539) (P 0x7c6f45)) (P 0xa97c726360)),(P 0x7b7673706c6a64605e5b5a5854524f4c46434240),(B 0x6d66605e5b585554524c46 60 (P 0x75706a645d4b) (P 0x70695d574b)),(P 0x72696761605a585755545251392d)]

theorem checkHp1_p11_24_84 : checkKAll (11) (119) 24 84 (Nat.land 0x209001200041040008001208001 (rangeMask 24 84)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_84 = true := by rfl

def hp1Cert_p11_24_96 : List CertTree :=
[(B 0x5e554f484642403d3937 54 (B 0 66 (P 0x7061b1a99a938e7c755b45) (P 0x6f635b5a58514c)) (B 0x5b5ab8b260 66 (P 0x6f6358) (P 0x7e72706a674c))),(P 0x5d5855514846),(P 0x5d5855514846),(B 0x5e554f484642403d3937 54 (B 0x75 66 (B 0x7254b89a7c6f5b4c 60 (P 0x7670) (P 0x7670)) (P 0x6f635b5a5851)) (B 0x6a5b5ab8b260 66 (P 0x6f63584c) (P 0x7e7270674c))),(P 0x69665a54aca69d7b675855524846403f3a3937)]

theorem checkHp1_p11_24_96 : checkKAll (11) (131) 24 96 (Nat.land 0x209001200041040008001208001 (rangeMask 24 96)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_96 = true := by rfl

def hp1Cert_p11_24_99 : List CertTree :=
[(B 0x675b5855524f4c494642403d3c 60 (P 0x6c5a4b) (B 0 81 (P 0x6c69615739) (B 0x75615e 66 (P 0x5d5448) (B 0x70 54 (X 0 (LeafCert.neitherK0 [(87,[(-52,1),(-37,-3),(-22,2),(-12,1)]),(47,[(-52,1),(-37,-1),(-22,1)]),(17,[(-52,-1)]),(57,[(-37,-1)])])) (K 0x635445))))),(B 0x5855524f4946 39 (P 0x726d676361605e4c) (P 0x726d6a676361605e5b4c)),(P 0x5a584e),(P 0x72675e5d5552514f49),(B 0x585552494846 60 (P 0x6c645a) (P 0x87786c696157)),(B 0x675b5855524f4c494642403d3c 66 (P 0xa09f93907c766661) (B 0x9f6a66 81 (P 0x75706139) (B 0x7061 54 (B 0 60 (P 0x634b) (X 0 LeafCert.inExtraK0)) (P 0x6d6354)))),(B 0x60585552514b494846454239 60 (P 0x63a9a3736c61) (P 0x726966a39a7061))]

theorem checkHp1_p11_24_99 : checkKAll (11) (134) 24 99 (Nat.land 0x209001200041040008001208001 (rangeMask 24 99)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_99 = true := by rfl

def hp1Cert_p11_24_105 : List CertTree :=
[(B 0x574f4945403f 84 (P 0x5b585552514c) (B 0x5143 81 (P 0x8e8b755e544b) (B 0x5446 66 (P 0x635b5855) (B 0x55 60 (B 0xab7660 54 (X 0x615a4c LeafCert.inExtraK0) (K 0x615a4c)) (B 0x6052 54 (P 0x6f615b5a) (P 0x69615a4c)))))),(P 0xa5615d57544b4645),(P 0x7e766f6a69605d5b5a54514b),(P 0x574f),(P 0x968e8b755e5d5754514b45423f),(B 0x7b57514f4b4945 66 (P 0x5b5855) (P 0x6d6658)),(B 0x6c665d5754514b4542403f3c3730 84 (P 0x583a) (B 0x60 60 (P 0x908e7349) (B 0x6f5249 39 (P 0x5834) (P 0x7e78696361)))),(B 0x5d58575251484643 84 (P 0x7b6c67) (P 0x6c67))]

theorem checkHp1_p11_24_105 : checkKAll (11) (140) 24 105 (Nat.land 0x209001200041040008001208001 (rangeMask 24 105)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 105)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 105)) (11))))) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) hp1Cert_p11_24_105 = true := by rfl

def hp0Cert_p11_24 : List (List CertTree) := [hp1Cert_p11_24_39,hp1Cert_p11_24_54,hp1Cert_p11_24_60,hp1Cert_p11_24_66,hp1Cert_p11_24_81,hp1Cert_p11_24_84,hp1Cert_p11_24_96,hp1Cert_p11_24_99,hp1Cert_p11_24_105]

theorem checkHp0_p11_24 : checkHp0Cert (11) 0x209001200041040008001208001 24 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [39,54,60,66,81,84,96,99,105] hp0Cert_p11_24 = true := by
  unfold hp0Cert_p11_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p11_24_105 ?_
  rfl

def hp0Cert_p11_39 : List (List CertTree) :=
[[(K 0x7e787672706f6c6a666361605e5d5b57555452514f4e4c4b)],[(B 0x7263a6a0696660a3756d6c5b55524f4c4b 54 (P 0x6461) (K 0x78767061))],[(P 0x6f6a645d5b585554514c4846),(P 0x6f6a645d5b5855514c4846)],[(B 0x6d6764615e5b58554f 66 (P 0x7e7c7675727048) (B 0xa37e705148 60 (P 0x694e4b) (X 0x4b LeafCert.inExtraK0))),(P 0x4e),(B 0x977c75726d6a6463615e5d5b5855514f 60 (P 0x4e4b) (K 0x4b)),(B 0x9f756764615b58554b48 60 (P 0x789493908d7c736c) (P 0x6f6c69))],[(B 0x64605e55524f4c4846 66 (P 0x67) (B 0x9a726a 60 (X 0x61 LeafCert.inExtraK0) D)),(B 0x73665a544f 66 (B 0x948e75675552 54 (P 0x5b) (K 0x7661)) (B 0x6f5552 54 (P 0x9c94877e706a63) (K 0x9c947e767063))),(B 0x64605e55524f4c4846 66 (P 0x67) (P 0x76726a)),(B 0x9d917b67666155524f4c4843 60 (P 0x64) (P 0x75726f))],[(B 0x6d675b5a58554f4c49 81 (P 0x6c64605e5448) (B 0x7c736f605e54 66 (P 0x5751) (B 0x51 60 (P 0x4b) (K 0)))),(B 0x99736c544c4b 54 (P 0x6f6d6967615e5b5a58) (P 0x66aca6a06961605e5b5a58)),(B 0x9a937876675d5a575554 54 (P 0x6d605e51) (P 0x6c605e51)),(P 0x75706c64605855),(B 0x6d5b5a58554f4c49 81 (P 0x61605e5448) (P 0x729f99938d877c6154)),(B 0x6c696663605d5a5754514845423c39 66 (P 0x675552) (B 0xae52 60 (P 0x88857e4c49) (P 0x726d584c49)))],[(P 0x615d5b),(P 0x5e5d5b58575552)]]

theorem checkHp0_p11_39 : checkHp0Cert (11) 0x209001200041040008001208001 39 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [54,60,66,81,84,96,99,105] hp0Cert_p11_39 = true := by rfl

def hp0Cert_p11_54 : List (List CertTree) :=
[[],[],[(B 0x756d646160574f4c 66 (P 0x67635d5b58555451) (P 0x7876726a69635a55545251))],[(P 0x887c76938d7b736d6764605e5a58),(K 0x7c7675706f6d6c696463605d5a58575554),(B 0x7b67615448 60 (P 0x978b7e7c787573706d6c6a58524f4c49) (P 0x7876757372706c64605a57514c4b))],[(B 0x6664524c 81 (B 0xa2787269635a54 66 D (B 0 84 D (X 0 LeafCert.inExtraK0))) (B 0x72615b54 84 (B 0x7b5e57 66 (P 0x6a51) (P 0x6a58)) (B 0x5e57 66 (P 0x6a5851) (P 0x75706f6a63)))),(B 0x967e7876737069666461 66 (P 0x63) D),(P 0x7b757370696664615e5b5852)],[(P 0x6c696766),(P 0x76736a696766645d5b5a),(P 0x6c6664),(B 0x7c67666460 81 (P 0x6c6361) (X 0x706d63 LeafCert.inExtraK0)),(B 0xa07b706d6a6764615e5b584f49 60 (P 0x6c) (P 0x4b))],[(B 0x6c64605d5a554b 96 (P 0x7c726f6963524c) (B 0x6963524c 66 (P 0x664f) (P 0x76726f6a))),(B 0x9669635a57 60 (P 0x55) (P 0x7b726c666460)),(P 0x5e5d),(P 0x6963615d5a),(P 0x76726f6c696663605d5a57),(B 0x7b6c64605d5a574b 96 (P 0x4c) (B 0x696352 66 (B 0x7e6a67 81 (P 0x5b) (B 0 84 (P 0x58) (X 0 LeafCert.inExtraK0))) (P 0x664f)))]]

theorem checkHp0_p11_54 : checkHp0Cert (11) 0x209001200041040008001208001 54 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [60,66,81,84,96,99,105] hp0Cert_p11_54 = true := by rfl

def hp0Cert_p11_60 : List (List CertTree) :=
[[],[],[(P 0x7c7675726f6d6a696664605e5d5b58575554)],[(B 0x69635a5754 84 (P 0x8e877c706d645e58) (B 0x8e7675676458 81 (P 0x5b) (K 0x61))),(P 0x6f6a69676663605b),(B 0x767573706a666463615e5b58 81 D (K 0))],[(P 0x706c6a69676664605d57555251),(P 0x706c6a6966636160),(P 0x8d7b766d6766646360),(P 0x767573726f6c696663605a5751)],[(B 0x676461585552 96 (P 0x6954) (P 0x72706f6a5a)),(P 0x696361),(P 0x696361),(B 0x786f696664605d5b5a54 66 D (P 0x6d58)),(P 0x6d6c67575552)]]

theorem checkHp0_p11_60 : checkHp0Cert (11) 0x209001200041040008001208001 60 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [66,81,84,96,99,105] hp0Cert_p11_60 = true := by rfl

def hp0Cert_p11_66 : List (List CertTree) :=
[[(P 0x676661605e5d5a5857)],[],[(P 0x6f6d636160),(P 0x6f6d636160),(P 0x73726f6c6a676663605d5754)],[(P 0x6f69),(P 0x6c),(B 0x6c61 81 (P 0x72706760) (P 0x7c7875706760)),(P 0x5d5b58)]]

theorem checkHp0_p11_66 : checkHp0Cert (11) 0x209001200041040008001208001 66 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [81,84,96,99,105] hp0Cert_p11_66 = true := by rfl

def hp0Cert_p11_81 : List (List CertTree) :=
[[],[(P 0x72706f6c69676664)],[(P 0x726f6d6c6a666463),(P 0x736f6d6c696663)],[(P 0x7b75),(P 0x6c6a67)]]

theorem checkHp0_p11_81 : checkHp0Cert (11) 0x209001200041040008001208001 81 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [84,96,99,105] hp0Cert_p11_81 = true := by rfl

def hp0Cert_p11_84 : List (List CertTree) :=
[[],[(P 0x6967)],[(P 0x6d6c),(P 0x7c7b766c)]]

theorem checkHp0_p11_84 : checkHp0Cert (11) 0x209001200041040008001208001 84 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [96,99,105] hp0Cert_p11_84 = true := by rfl

def hp0Cert_p11_96 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p11_96 : checkHp0Cert (11) 0x209001200041040008001208001 96 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [99,105] hp0Cert_p11_96 = true := by rfl

def hp0Cert_p11_99 : List (List CertTree) :=
[[]]

theorem checkHp0_p11_99 : checkHp0Cert (11) 0x209001200041040008001208001 99 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [105] hp0Cert_p11_99 = true := by rfl

def hp0Cert_p11_105 : List (List CertTree) :=
[]

theorem checkHp0_p11_105 : checkHp0Cert (11) 0x209001200041040008001208001 105 (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) [] hp0Cert_p11_105 = true := by rfl

def treeCert_p11 : List (List (List CertTree)) := [hp0Cert_p11_0,hp0Cert_p11_15,hp0Cert_p11_21,hp0Cert_p11_24,hp0Cert_p11_39,hp0Cert_p11_54,hp0Cert_p11_60,hp0Cert_p11_66,hp0Cert_p11_81,hp0Cert_p11_84,hp0Cert_p11_96,hp0Cert_p11_99,hp0Cert_p11_105]

theorem checkTree_p11 : checkForSCert (11) (inExtraK0 (11)) (inExtra (11)) (inLoss (11)) treeCert_p11 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(11 : Int))) = 0x209001200041040008001208001 := by rfl
  have hA : (Nat.land 0x209001200041040008001208001 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x209001200041040008001208001 = [0,15,21,24,39,54,60,66,81,84,96,99,105] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p11
  refine checkForSCertLoop_cons checkHp0_p11_0 ?_
  refine checkForSCertLoop_cons checkHp0_p11_15 ?_
  refine checkForSCertLoop_cons checkHp0_p11_21 ?_
  refine checkForSCertLoop_cons checkHp0_p11_24 ?_
  refine checkForSCertLoop_cons checkHp0_p11_39 ?_
  refine checkForSCertLoop_cons checkHp0_p11_54 ?_
  refine checkForSCertLoop_cons checkHp0_p11_60 ?_
  refine checkForSCertLoop_cons checkHp0_p11_66 ?_
  refine checkForSCertLoop_cons checkHp0_p11_81 ?_
  refine checkForSCertLoop_cons checkHp0_p11_84 ?_
  refine checkForSCertLoop_cons checkHp0_p11_96 ?_
  refine checkForSCertLoop_cons checkHp0_p11_99 ?_
  refine checkForSCertLoop_cons checkHp0_p11_105 ?_
  rfl

end Gk04
