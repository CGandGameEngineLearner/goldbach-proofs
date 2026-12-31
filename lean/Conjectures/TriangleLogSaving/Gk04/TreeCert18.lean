import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m12_14_42 : List CertTree :=
[(P 0x63)]

theorem checkHp1_m12_14_42 : checkKAll (-12) (44) 14 42 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 42)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_42 = true := by rfl

def hp1Cert_m12_14_44 : List CertTree :=
[]

theorem checkHp1_m12_14_44 : checkKAll (-12) (46) 14 44 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 44)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (peelOutside (46) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_44 = true := by rfl

def hp1Cert_m12_14_47 : List CertTree :=
[(P 0x6b69605f5b55)]

theorem checkHp1_m12_14_47 : checkKAll (-12) (49) 14 47 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 47)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (peelOutside (49) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_47 = true := by rfl

def hp1Cert_m12_14_51 : List CertTree :=
[(P 0x6160)]

theorem checkHp1_m12_14_51 : checkKAll (-12) (53) 14 51 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 51)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_51 = true := by rfl

def hp1Cert_m12_14_59 : List CertTree :=
[(P 0x645e5c),(P 0x615c5b),(P 0x615c5b)]

theorem checkHp1_m12_14_59 : checkKAll (-12) (61) 14 59 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 59)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_59 = true := by rfl

def hp1Cert_m12_14_66 : List CertTree :=
[(P 0x61585251),(P 0x615d5b5754),(P 0x706a6662),(P 0x5d5b),(P 0x615d5b5754),(P 0x6f8f71615b55544f4c)]

theorem checkHp1_m12_14_66 : checkKAll (-12) (68) 14 66 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 66)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_66 = true := by rfl

def hp1Cert_m12_14_71 : List CertTree :=
[(P 0x5e5b59555250),(P 0x5955)]

theorem checkHp1_m12_14_71 : checkKAll (-12) (73) 14 71 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 71)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_71 = true := by rfl

def hp1Cert_m12_14_77 : List CertTree :=
[(B 0x5853 42 (P 0x65) D),(B 0x675b58534c4a494846454241 42 (P 0x4d) D),(P 0x6455535243413d39)]

theorem checkHp1_m12_14_77 : checkKAll (-12) (79) 14 77 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 77)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_77 = true := by rfl

def hp1Cert_m12_14_84 : List CertTree :=
[(B 0x9e58514b 71 (P 0x524f) (P 0x614f)),(B 0x5d51494542403f3a 44 (P 0x6257545248) (B 0x63 59 (P 0x5343) (B 0x589e67 42 (P 0x46) (P 0x6154)))),(P 0x5e),(P 0x524c49),(P 0x5753514c4945),(P 0x6e665a4f),(B 0x595552 29 D (P 0x51)),(B 0x9a625f534a4945423f3a3634 59 (P 0x574f43) (P 0x8f6f))]

theorem checkHp1_m12_14_84 : checkKAll (-12) (86) 14 84 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 84)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_84 = true := by rfl

def hp1Cert_m12_14_86 : List CertTree :=
[(B 0x554a484645 42 (P 0x5c) D),(P 0x615e5c5452484645434140),(P 0x545250),(P 0x55544f),(P 0x625756544846),(P 0x615e5c545249484645434140),(B 0x564a494645424140 42 (P 0x555250) D),(B 0x5956554a46 42 (P 0x6c68) (P 0x5c))]

theorem checkHp1_m12_14_86 : checkKAll (-12) (88) 14 86 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 86)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_86 = true := by rfl

def hp1Cert_m12_14_92 : List CertTree :=
[(B 0x534b44 77 D (B 0x4c49 86 (P 0x644643) (B 0x4340 71 (P 0x524f) (P 0x614f)))),(P 0x50),(B 0x5750484544 42 (P 0x6c68) (P 0x56)),(B 0xa646443b3a3937 42 (P 0x6456555352504a) (B 0x5650 84 (P 0x4236) D))]

theorem checkHp1_m12_14_92 : checkKAll (-12) (94) 14 92 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 92)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_92 = true := by rfl

def hp1Cert_m12_14_99 : List CertTree :=
[(B 0xb29e5d4b3c393736333130 84 (P 0x5451) (B 0x42 44 (P 0x49) (B 0x51 51 (P 0x80716e5f) (B 0 66 (P 0x856e6645) (B 0x57 47 (P 0x67635445) (B 0x54 59 (P 0x605245) (B 0 77 (P 0x625e5b58) (B 0x5b 86 (P 0x5c52) (P 0x9d52))))))))),(B 0x6c5145423d3a363433302e2b 44 (P 0x6257549e94604939) (B 0x60 59 (P 0x58575343) (B 0x9e9d57 77 (P 0x31) (P 0x675440ad58)))),(B 0x49ac6252453d 29 (P 0x58575142) (P 0x6b66635e575142)),(P 0x4b4945),(B 0x9d625f4a45413d363433 51 (P 0x4b) (B 0x6e 66 (B 0x8e81695a 44 D (P 0x39)) (P 0x5a))),(B 0x6c5145423d3a363433302e2b 44 (P 0x9d8e6762549460) (B 0x604939 59 (P 0x534843) (P 0x8e706f5748))),(B 0x555248464541 42 (B 0x5c 71 D (P 0x6c6b)) (P 0x6b5c)),(B 0x504c453d3b 51 (B 0x5f 66 D (P 0x69)) (P 0x579e5f))]

theorem checkHp1_m12_14_99 : checkKAll (-12) (101) 14 99 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 99)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 99)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_99 = true := by rfl

def hp1Cert_m12_14_107 : List CertTree :=
[(B 0xb544413c373534 51 (P 0x5f5350) (B 0 66 (P 0x6e695f5a) (B 0 99 (P 0x6657483633) (B 0x33 42 (P 0x6c684a47) (B 0x47 84 (P 0x514542) D))))),(B 0x444241 42 (P 0x4d4a) (B 0 84 (P 0x4845) D)),(P 0x716657484544),(B 0x413935 84 (P 0x71665544434236) (B 0x4542 42 (P 0x47433b) D)),(B 0x444241 42 (P 0x4d4a) (B 0 84 (P 0x4845) D)),(B 0x44413d39363534 42 (P 0x66579e4d47) (B 0x47 51 (B 0x50 66 D (P 0x63)) (P 0x5650)))]

theorem checkHp1_m12_14_107 : checkKAll (-12) (109) 14 107 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 107)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 107)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 107)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_107 = true := by rfl

def hp1Cert_m12_14_117 : List CertTree :=
[(B 0x4e3f3c3a373433302b2a 44 (P 0x494231) (B 0x42 51 (P 0x6e5f49) (B 0x49 107 (P 0x6556443531) (B 0x312e 66 (P 0x57) (P 0x58))))),(B 0x3f393734 42 (P 0x474240) (B 0 99 (P 0x4f423d) (B 0x36 84 (B 0x54 47 (P 0x453d) (B 0xac45 51 D (P 0x71))) D))),(P 0x56533f),(P 0x423f),(B 0x5647443f3a393735343130 42 (P 0x4a40) (P 0x6540))]

theorem checkHp1_m12_14_117 : checkKAll (-12) (119) 14 117 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 117)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 117)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_117 = true := by rfl

def hp1Cert_m12_14_119 : List CertTree :=
[(B 0x39352e2b2a292825242220 51 (P 0xb2b0afa3a19e716e5f4441) (B 0 66 (P 0x6254b5b0a3a1806e53) (B 0 42 (P 0x6cb5b27e69504d4a3b38) (B 0x4a3b38 84 (P 0x6f6c6665543f) (B 0 99 (P 0x45423d3a373330) D))))),(B 0x3b3533312a252422201f 42 (P 0xa5a2a15c56544d473829) (B 0x443829 51 (P 0x534a4132) (B 0 66 (P 0x62595041) (B 0 84 (P 0x6b666054533f) (B 0 99 (P 0x424039302e21) D))))),(P 0x928a6c56504d47453b3938353433312a),(B 0x393835332b29 84 (P 0x4d48423f3a302a) D),(P 0x9182706a61403b3a393835343331),(P 0x4d48423f3a393835302b),(B 0x43403b393835343331 59 (P 0x3a) (P 0x9182706a)),(B 0x4439353324 84 (P 0xa99d6c6b605145423f302a) (B 0x452a 42 (P 0x23) D)),(B 0x5d4538363533302e2b2921201f1c 44 (P 0x6c6ab2ada3623d) (B 0x3d3925 84 (P 0x4d4c44423a2a) (B 0x57422a 59 (P 0x524c4334) (B 0x4c34 51 (P 0x69442c) (B 0x44 77 (P 0x4931) (B 0x72 66 (B 0x3b 42 (P 0x23) (B 0 47 (B 0 71 (P 0x37) (B 0 86 (B 0 92 (P 0x22) (K 0)) (P 0x28))) (P 0x3c))) (P 0x5c3b))))))),(P 0x4a493d3b3a393835)]

theorem checkHp1_m12_14_119 : checkKAll (-12) (121) 14 119 (Nat.land 0xa00808105020840808940024024000 (rangeMask 14 119)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 119)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_14_119 = true := by rfl

def hp0Cert_m12_14 : List (List CertTree) := [hp1Cert_m12_14_42,hp1Cert_m12_14_44,hp1Cert_m12_14_47,hp1Cert_m12_14_51,hp1Cert_m12_14_59,hp1Cert_m12_14_66,hp1Cert_m12_14_71,hp1Cert_m12_14_77,hp1Cert_m12_14_84,hp1Cert_m12_14_86,hp1Cert_m12_14_92,hp1Cert_m12_14_99,hp1Cert_m12_14_107,hp1Cert_m12_14_117,hp1Cert_m12_14_119]

theorem checkHp0_m12_14 : checkHp0Cert (-12) 0xa00808105020840808940024024000 14 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [17,26,29,42,44,47,51,59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_14 = true := by
  unfold hp0Cert_m12_14
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_14_119 ?_
  rfl

def hp1Cert_m12_17_42 : List CertTree :=
[]

theorem checkHp1_m12_17_42 : checkKAll (-12) (47) 17 42 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 42)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 42)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_42 = true := by rfl

def hp1Cert_m12_17_44 : List CertTree :=
[]

theorem checkHp1_m12_17_44 : checkKAll (-12) (49) 17 44 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 44)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (peelOutside (49) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_44 = true := by rfl

def hp1Cert_m12_17_47 : List CertTree :=
[]

theorem checkHp1_m12_17_47 : checkKAll (-12) (52) 17 47 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 47)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (peelOutside (52) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_47 = true := by rfl

def hp1Cert_m12_17_51 : List CertTree :=
[(P 0x5a5452),(P 0x71676362605b54),(P 0x6664605e5b5452)]

theorem checkHp1_m12_17_51 : checkKAll (-12) (56) 17 51 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 51)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 51)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 51)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_51 = true := by rfl

def hp1Cert_m12_17_59 : List CertTree :=
[(P 0x615c)]

theorem checkHp1_m12_17_59 : checkKAll (-12) (64) 17 59 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 59)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_59 = true := by rfl

def hp1Cert_m12_17_66 : List CertTree :=
[(P 0x69605a57),(P 0x615a5755),(P 0x69615c5a57535251)]

theorem checkHp1_m12_17_66 : checkKAll (-12) (71) 17 66 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 66)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 66)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 66)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_66 = true := by rfl

def hp1Cert_m12_17_71 : List CertTree :=
[(B 0x645e5b57504b474645 42 (P 0x4d) D),(P 0x946a64615e575550),(P 0x7e72716964605f5e50),(P 0x59)]

theorem checkHp1_m12_17_71 : checkKAll (-12) (76) 17 71 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 71)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_71 = true := by rfl

def hp1Cert_m12_17_77 : List CertTree :=
[(B 0x6462534b4a4543413c 42 (P 0x47) D),(P 0x5b534f4c4b4a),(B 0x62534b4a4645413c3a36 42 (P 0x5e47) D)]

theorem checkHp1_m12_17_77 : checkKAll (-12) (82) 17 77 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 77)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_77 = true := by rfl

def hp1Cert_m12_17_84 : List CertTree :=
[(B 0x604e4b46433c3a3731 47 (P 0x88857e705b45) (B 0x6f6457524c45 59 (P 0x7c725b) (B 0x5b 66 (P 0x39) (B 0x6154 44 (P 0x58) (P 0x42))))),(P 0x5e),(P 0x544f4b43),(P 0x5e5b57514b),(P 0x49),(P 0x5d5b59554b433f3d3c3a),(B 0x62534b4a433f3c3a33 66 (P 0x69514f39) (P 0x71655754))]

theorem checkHp1_m12_17_84 : checkKAll (-12) (89) 17 84 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 84)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_84 = true := by rfl

def hp1Cert_m12_17_86 : List CertTree :=
[(B 0x4b4a4846454341403c38 42 (P 0x5c584f47) D),(P 0x5756524b),(P 0x625a5752514b),(B 0x615c57524b48434140 42 (P 0x564a47) D),(B 0x975b4b4a4846454341403c38 42 (P 0x5547) D),(B 0x514f4b4a4846 44 D (P 0x60))]

theorem checkHp1_m12_17_86 : checkKAll (-12) (91) 17 86 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 86)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_86 = true := by rfl

def hp1Cert_m12_17_92 : List CertTree :=
[(B 0x4b45443c3b3632312d 42 (P 0x41403a38) D),(B 0x6461534b494544403c3b3736 42 (P 0x4138) D),(B 0x5b4f4b484544403c3b3a 42 (P 0x41) D),(B 0x4b443f3c3b322d2b 26 (P 0x625346be604e3130) (B 0x97959262534337313028 51 (P 0x5f) (P 0x66))),(B 0x534b494443 26 (P 0x46) (B 0x4f40 47 (P 0x5b55) (P 0x6a6455)))]

theorem checkHp1_m12_17_92 : checkKAll (-12) (97) 17 92 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 92)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_92 = true := by rfl

def hp1Cert_m12_17_99 : List CertTree :=
[(B 0x514e49484645423f 66 (P 0x55) (P 0x69)),(P 0x514c494845),(B 0x554a4948 44 D (P 0x51)),(B 0x5349484442 66 (P 0x6e) (P 0x57))]

theorem checkHp1_m12_17_99 : checkKAll (-12) (104) 17 99 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 99)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 99)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 99)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_99 = true := by rfl

def hp1Cert_m12_17_107 : List CertTree :=
[(B 0x4e4b443c36352d2c23221e 92 (P 0x4943403d1f) (B 0x3128 59 (P 0x9461ac8b88817f70643d34) (B 0x3a 42 (P 0x4a4947403d29) (B 0 84 (P 0xa1979592816f6027) D)))),(P 0x4b49474544),(B 0x4b44433f3d3c3735312d2c28 42 (P 0x71544829) (P 0x816f47)),(B 0x4644 44 D (P 0x49)),(B 0x4b494544403c3a 86 (P 0x46) (B 0x3d 42 (P 0x4a41) (B 0 84 (P 0x483f) D))),(B 0x5d4844413c3a39 42 (B 0x684f47 51 (P 0x50) (P 0x66)) (P 0x564f47))]

theorem checkHp1_m12_17_107 : checkKAll (-12) (112) 17 107 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 107)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_107 = true := by rfl

def hp1Cert_m12_17_117 : List CertTree :=
[(B 0x4e3f3c373633302e2d 47 (P 0x68615446453a31) (B 0xb5aca0945445 84 (P 0x43) (P 0x5743))),(P 0x4b433a),(P 0x45423f),(B 0x5b45 51 (P 0x4440) (B 0x4340 77 (P 0x6e5e) (P 0x46))),(P 0x857c6c6643),(P 0x454341),(P 0x4b433a),(P 0x4e4b49484645423a36343331),(B 0x4b47443a363433312e2d2c2b 86 (P 0x46413f3d3c) (B 0x563d 47 (B 0x3c 42 (P 0x5541) (P 0x504941)) (P 0x65a5a36e3c)))]

theorem checkHp1_m12_17_117 : checkKAll (-12) (122) 17 117 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 117)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 117)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_117 = true := by rfl

def hp1Cert_m12_17_119 : List CertTree :=
[(B 0x3c3b373635342e2d2b29 86 (P 0x403d3a38) (B 0x40 42 (P 0x958e5c564d38) (B 0x38 51 (P 0x4341) (B 0 59 (P 0x4f463d31) (B 0 66 (P 0x5550) (B 0 77 (P 0x4c4931) (B 0 47 (P 0x5b524631) (B 0xa946 71 (P 0x55) (P 0xb5975855))))))))),(B 0x685d4d48473c3b38373635342d 59 (B 0 77 (B 0 44 D (B 0 51 (P 0x44) (B 0 66 (P 0x53) (B 0 84 (B 0 86 (P 0x43) (B 0 92 D (K 0))) (P 0x45))))) (P 0x4c)) (P 0x6f)),(B 0x613c3b3837363534 84 (P 0x4233) D),(B 0x703c3b3837363534 44 (P 0x523d) (P 0x52433d)),(B 0x48423c3837 42 (P 0x684a3b) (P 0x4a3b)),(P 0x4a45433c3b3837)]

theorem checkHp1_m12_17_119 : checkKAll (-12) (124) 17 119 (Nat.land 0xa00808105020840808940024024000 (rangeMask 17 119)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 119)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 119)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_17_119 = true := by rfl

def hp0Cert_m12_17 : List (List CertTree) := [hp1Cert_m12_17_42,hp1Cert_m12_17_44,hp1Cert_m12_17_47,hp1Cert_m12_17_51,hp1Cert_m12_17_59,hp1Cert_m12_17_66,hp1Cert_m12_17_71,hp1Cert_m12_17_77,hp1Cert_m12_17_84,hp1Cert_m12_17_86,hp1Cert_m12_17_92,hp1Cert_m12_17_99,hp1Cert_m12_17_107,hp1Cert_m12_17_117,hp1Cert_m12_17_119]

theorem checkHp0_m12_17 : checkHp0Cert (-12) 0xa00808105020840808940024024000 17 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [26,29,42,44,47,51,59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_17 = true := by
  unfold hp0Cert_m12_17
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_17_119 ?_
  rfl

def hp1Cert_m12_26_42 : List CertTree :=
[(P 0x6a5e5b5a585755)]

theorem checkHp1_m12_26_42 : checkKAll (-12) (56) 26 42 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 42)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_42 = true := by rfl

def hp1Cert_m12_26_44 : List CertTree :=
[]

theorem checkHp1_m12_26_44 : checkKAll (-12) (58) 26 44 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 44)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 44)) (peelOutside (58) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 44)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_44 = true := by rfl

def hp1Cert_m12_26_47 : List CertTree :=
[(P 0x5e5b585755),(P 0x6b675c5b5a55),(P 0x52)]

theorem checkHp1_m12_26_47 : checkKAll (-12) (61) 26 47 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 47)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_47 = true := by rfl

def hp1Cert_m12_26_51 : List CertTree :=
[(P 0x6966),(P 0x6a64635b),(P 0x6e66645f5b57)]

theorem checkHp1_m12_26_51 : checkKAll (-12) (65) 26 51 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 51)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_51 = true := by rfl

def hp1Cert_m12_26_59 : List CertTree :=
[(B 0x64605e5c5b5755534e494645 42 (P 0x50) D),(P 0x52)]

theorem checkHp1_m12_26_59 : checkKAll (-12) (73) 26 59 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 59)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 59)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 59)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_59 = true := by rfl

def hp1Cert_m12_26_66 : List CertTree :=
[(P 0x605e5b5a),(P 0x63),(P 0x715e5c)]

theorem checkHp1_m12_26_66 : checkKAll (-12) (80) 26 66 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 66)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 66)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_66 = true := by rfl

def hp1Cert_m12_26_71 : List CertTree :=
[(B 0xa96c594e4645403f 42 (P 0x615b4a47) D),(B 0x6f6c655e59585554514e4d 44 (P 0x49) (B 0 47 D (B 0 51 D (K 0))))]

theorem checkHp1_m12_26_71 : checkKAll (-12) (85) 26 71 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 71)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_71 = true := by rfl

def hp1Cert_m12_26_77 : List CertTree :=
[(B 0x8e5b545351 42 (P 0x5c) D),(P 0x726864605c585554514e4d4c494745),(B 0x534e453f 42 (P 0x726f6c656461605855514d4741) D)]

theorem checkHp1_m12_26_77 : checkKAll (-12) (91) 26 77 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 77)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 77)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 77)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_77 = true := by rfl

def hp1Cert_m12_26_84 : List CertTree :=
[(B 0x6c604e453d3633302b 77 (P 0x6257554c2e) (B 0x4631 42 (P 0x886f6b5c4a) (B 0xac6f51 71 (P 0x5857555234) (B 0x928e5b37 44 (P 0x69676352) (B 0x67 51 (P 0x4b) (P 0x8864)))))),(P 0x6564615c56555451504e4c4a47463d3a),(P 0x646362605e58544e484643),(B 0x7061605b5a55544f4e4b46 44 D (P 0x57)),(P 0x59585553514e49464543),(P 0x6461605b585553514e49464543),(B 0x8f62605a4e484643 51 (P 0x69666354) (B 0x8e726663 59 (P 0x4945) (B 0 47 (X 0x45 LeafCert.inExtraK0) (X 0x45 LeafCert.inExtraK0)))),(P 0x5d504e4c4743),(B 0x62534e4a3a 42 (P 0x5c5b555451474640) (B 0x6f6040 66 (B 0x5f5a 47 (P 0x5e5b55544b45) (B 0x695545 44 (P 0x5b5442) (B 0x6642 51 D (B 0x63 59 (X 0 LeafCert.inExtraK0) (P 0x49))))) (P 0x715f54)))]

theorem checkHp1_m12_26_84 : checkKAll (-12) (98) 26 84 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 84)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 84)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_84 = true := by rfl

def hp1Cert_m12_26_86 : List CertTree :=
[(B 0x6c604e46453f36302e 42 (P 0x3b38) D),(B 0x7e6f6c6b6564605c56514e4a4645403f 44 (P 0x3a) (B 0 47 D (B 0 51 D (B 0 59 (P 0x43) (B 0 66 (P 0x3c) (K 0)))))),(B 0x615e59514e464543403f 42 (B 0x6455544a38 44 (P 0x3a) (B 0 47 D (B 0 51 D (B 0 66 (P 0x3c) (K 0))))) D)]

theorem checkHp1_m12_26_86 : checkKAll (-12) (100) 26 86 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 86)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_86 = true := by rfl

def hp1Cert_m12_26_92 : List CertTree :=
[(B 0x534e4944 86 (P 0x5250) (B 0x5f504643 71 (P 0x615855) (P 0x645855))),(P 0x5451),(P 0x5e5b5854514e),(B 0x604e4846443b363231 42 (P 0x4d4938) (B 0x6f40 51 (P 0x41) (B 0x53 66 (B 0x625750 59 (P 0x7154513d) (B 0x51 71 (P 0x5d52) (B 0 77 D (B 0 44 (B 0x4c3a 47 D (X 0 LeafCert.inExtraK0)) (B 0x4c3a 47 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)))))) (P 0x625f5450)))),(B 0x4e4645443432 77 D (B 0x5149 44 (P 0x589a905e52) (B 0x905e524c 47 (P 0x55) (P 0x6a))))]

theorem checkHp1_m12_26_92 : checkKAll (-12) (106) 26 92 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 92)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_92 = true := by rfl

def hp1Cert_m12_26_99 : List CertTree :=
[(B 0x5d514e49423f3a 92 (P 0x605f53504440) (B 0x403d 42 (P 0x6f685c) (B 0 86 (P 0x524f43) (B 0x46 71 (P 0x5552) (P 0x645855))))),(P 0x5655514e4d49474645423f3b3a),(P 0x826763605d514e4946453f3a),(P 0x5552514e4b4948464542),(P 0x59554e4c46454442),(P 0x514f4e4c49),(P 0x514f4e4c49),(P 0x5a5553514e494542413f),(B 0x5d514e423a 42 (P 0x5655544d4947463b37) (B 0x866f494637 71 (P 0x524743) (B 0xa17064585554 44 (B 0x3d 47 (P 0x40) (B 0 51 D (B 0 59 D (P 0x5b)))) (P 0x633d)))),(P 0x413f3a38),(P 0x6053514e494442403f)]

theorem checkHp1_m12_26_99 : checkKAll (-12) (113) 26 99 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 99)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 99)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_99 = true := by rfl

def hp1Cert_m12_26_107 : List CertTree :=
[(B 0x4e443f35302c2b231e1c1916 42 (P 0x4d4a46434120) (B 0x41 51 (P 0x565350464329) (B 0x50 66 (P 0x6562464338) (B 0x6e5f 84 (P 0x6f5754464327) (B 0 99 (P 0x45434218) D))))),(B 0x5c4e453f3635302e2b2927 51 (P 0x2c) (B 0xa992726c68504a44 86 (P 0x38) (B 0x5b56 44 (P 0x25) (B 0 47 D (B 0 77 (P 0x46) (B 0x31 59 (P 0x34) (B 0 66 (P 0x3b) (B 0 84 (P 0x2a) (B 0 71 (K 0x4037) (K 0x4037)))))))))),(B 0x47433f3635312c 84 (B 0x6f605730 66 (B 0x686662544241 77 (P 0x5b37) (B 0x37 47 D (B 0 51 D (B 0 59 D (B 0 71 (P 0x46) (B 0 86 (P 0x2e) (X 0 LeafCert.inExtraK0))))))) (P 0x6596948e7154444241)) D),(B 0x615a55473f3a363531 84 (B 0x7f71706f6c5b30 66 (B 0x41 51 D (B 0 71 (P 0x3d) (B 0 77 (P 0x37) (X 0 LeafCert.inExtraK0)))) (P 0x4241)) D),(B 0x579e9c6f6b60473635302c2b2a 66 (B 0x6e6866624241 47 (P 0x453a) (B 0 51 D (B 0 71 (P 0x3d3a) (B 0 59 (B 0x713a 77 (X 0 LeafCert.inExtraK0) (P 0x37)) (B 0x713a 77 (P 0x37) (X 0 LeafCert.inExtraK0)))))) (P 0x65a6967154444241)),(B 0x595655474645433f363531 59 (P 0x4c) (P 0x7f704c)),(B 0x4e443f35 42 (P 0x5c54504d49454120) (B 0x23 84 (P 0x9c6f6b605036302c2a27) D)),(P 0x5049484746)]

theorem checkHp1_m12_26_107 : checkKAll (-12) (121) 26 107 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 107)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_107 = true := by rfl

def hp1Cert_m12_26_117 : List CertTree :=
[(B 0x574e4846433f3937361f 107 (P 0x655647443d) (B 0x3d3a 42 (P 0x4d40) (B 0x40 86 (P 0x524f) (B 0x4f 71 (P 0x5d) (P 0x5e))))),(B 0xa16b5c4d4a473f3d3b3a 86 (B 0x5646 71 (P 0x55) (P 0x54)) (P 0x64564b46)),(B 0xa9574e4b4948453f393736333130 47 (P 0x2e) (B 0x95634f 84 (P 0x60) D)),(B 0xa15a544b46 84 (P 0x57) (P 0x71)),(P 0x4b4945),(B 0x817f71706f614e4b453f 44 (P 0x51) D),(B 0x818071706f614e4b453f 51 (P 0x726a5b) (P 0x53)),(P 0x4b4945),(B 0xa9574e4b4948453f393736333130 47 (P 0x2e) (B 0x95634f 77 (B 0x62 66 D (P 0x41)) (P 0x62))),(B 0xac443f3d363533 42 (B 0x5c4d4741 71 (B 0xa15d 86 D (P 0x5655)) (P 0xa1966b5654)) (P 0x6e5fa1655650474137))]

theorem checkHp1_m12_26_117 : checkKAll (-12) (131) 26 117 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 117)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 117)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_117 = true := by rfl

def hp1Cert_m12_26_119 : List CertTree :=
[(B 0x4944403f3d3b3a38373635 47 (P 0x46) (P 0x5846)),(B 0x4e443f3a38373531302b29 47 D (B 0x62534928 71 (P 0x706a646158) (P 0x826a43))),(P 0x61524e4c4b443f3a38373531302b29),(P 0x4f4e4c4443403f3a383735),(P 0x4d4c49443a3837),(P 0x4f4e4c49443f3a383735),(B 0x534e49443f3a38353130 71 D (P 0x40)),(P 0x5c53514e4c4544423f3a383735312b29),(P 0x4a494544)]

theorem checkHp1_m12_26_119 : checkKAll (-12) (133) 26 119 (Nat.land 0xa00808105020840808940024024000 (rangeMask 26 119)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 119)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 119)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_26_119 = true := by rfl

def hp0Cert_m12_26 : List (List CertTree) := [hp1Cert_m12_26_42,hp1Cert_m12_26_44,hp1Cert_m12_26_47,hp1Cert_m12_26_51,hp1Cert_m12_26_59,hp1Cert_m12_26_66,hp1Cert_m12_26_71,hp1Cert_m12_26_77,hp1Cert_m12_26_84,hp1Cert_m12_26_86,hp1Cert_m12_26_92,hp1Cert_m12_26_99,hp1Cert_m12_26_107,hp1Cert_m12_26_117,hp1Cert_m12_26_119]

theorem checkHp0_m12_26 : checkHp0Cert (-12) 0xa00808105020840808940024024000 26 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [29,42,44,47,51,59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_26 = true := by
  unfold hp0Cert_m12_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_26_119 ?_
  rfl

def hp1Cert_m12_29_42 : List CertTree :=
[]

theorem checkHp1_m12_29_42 : checkKAll (-12) (59) 29 42 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 42)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_42 = true := by rfl

def hp1Cert_m12_29_44 : List CertTree :=
[(P 0x5c5b5a58575452)]

theorem checkHp1_m12_29_44 : checkKAll (-12) (61) 29 44 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 44)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 44)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 44)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_44 = true := by rfl

def hp1Cert_m12_29_47 : List CertTree :=
[(P 0x5c585755)]

theorem checkHp1_m12_29_47 : checkKAll (-12) (64) 29 47 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 47)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_47 = true := by rfl

def hp1Cert_m12_29_51 : List CertTree :=
[(P 0x5554),(P 0x6e6a67646362605754),(P 0x6a6664605f5e)]

theorem checkHp1_m12_29_51 : checkKAll (-12) (68) 29 51 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 51)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_51 = true := by rfl

def hp1Cert_m12_29_59 : List CertTree :=
[(P 0x72706e6a66615f5c54534c4b49)]

theorem checkHp1_m12_29_59 : checkKAll (-12) (76) 29 59 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 59)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 59)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 59)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_59 = true := by rfl

def hp1Cert_m12_29_66 : List CertTree :=
[(P 0x706f6b5c5b5a57),(B 0x8f7c716361554c49454342 42 (P 0x5e4f46) D)]

theorem checkHp1_m12_29_66 : checkKAll (-12) (83) 29 66 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 66)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_66 = true := by rfl

def hp1Cert_m12_29_71 : List CertTree :=
[(B 0x8e8c625b5957525049474542403d3a 42 (P 0x41) D)]

theorem checkHp1_m12_29_71 : checkKAll (-12) (88) 29 71 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 71)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_71 = true := by rfl

def hp1Cert_m12_29_77 : List CertTree :=
[(B 0x5f5a534a454342413a 42 (P 0x3b) D),(B 0x6c423a37 42 (P 0x4746413b) D)]

theorem checkHp1_m12_29_77 : checkKAll (-12) (94) 29 77 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 77)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_77 = true := by rfl

def hp1Cert_m12_29_84 : List CertTree :=
[(P 0x5e4d484743),(P 0x948e8b6f6c6b62605149423f3d3a),(P 0x5f585755514f4c48),(P 0x5f9692716959574f4b49),(P 0x676663615e5c5754534c4945),(B 0x8e8b876e6963554f48 59 (P 0x655e4c) (B 0x514c 42 (P 0x52) (B 0 51 D (X 0 LeafCert.inExtraK0)))),(P 0x5d55514c484743),(B 0x62534a4843413f 44 (P 0x605f58545142) (B 0x604f 51 (P 0x49) (B 0x54 59 (B 0x714c 42 (P 0x4740) (B 0x88706540 66 (X 0 LeafCert.inExtraK0) (P 0x45))) (P 0x7151))))]

theorem checkHp1_m12_29_84 : checkKAll (-12) (101) 29 84 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 84)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_84 = true := by rfl

def hp1Cert_m12_29_86 : List CertTree :=
[(P 0x695c5655545250),(B 0x56555452 44 D (P 0x60))]

theorem checkHp1_m12_29_86 : checkKAll (-12) (103) 29 86 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 86)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_86 = true := by rfl

def hp1Cert_m12_29_92 : List CertTree :=
[(B 0x4844433b393734 44 (P 0x5f58575351504c4942) (B 0x60 51 (P 0x695f5753514c4941) (B 0x5453 66 (B 0x90666250 42 (P 0x38) (B 0x6f 59 (P 0x6a4f493d) (B 0x49 71 (P 0x40) (B 0 77 D (B 0 47 (X 0x4f3d LeafCert.inExtraK0) (X 0x4f3d LeafCert.inExtraK0)))))) (P 0x66625f5750)))),(B 0x494844 42 (P 0x64565553504a) (B 0x5650 47 (P 0x6a615b5554) (P 0x706455)))]

theorem checkHp1_m12_29_92 : checkKAll (-12) (109) 29 92 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 92)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_92 = true := by rfl

def hp1Cert_m12_29_99 : List CertTree :=
[(B 0x5c56553b3a39383634 71 (P 0x6c) (P 0x6b)),(B 0x5d4543403a3934 47 (P 0x696663605a585451484233) (B 0x54 59 (P 0x7167666361575149423f) (B 0x579d66 71 (P 0x9e8e67636059514b) (B 0x63 42 (P 0x55514c47423d) (B 0 66 (B 0x705e5a4c4842 51 (B 0 77 (K 0) (P 0x37)) (P 0x58)) (B 0x8e70624c42 51 (P 0x6e60) (B 0x60 77 (P 0x37) (K 0x4f)))))))),(P 0x8785838071695d5a544948464240),(P 0x7d6e58),(B 0x7c716f615452 42 (P 0x56) (P 0x7f7065)),(B 0x62968d6a635d4945 42 (P 0x46) (P 0x46)),(P 0x4b49474540),(P 0x7d6e58),(B 0x5d544543403a393634 47 (P 0x66636058575149484233) (B 0 59 (B 0x6a9d9a8f8b807f716f61 42 (P 0x3d) (B 0 51 (P 0x5f) (B 0 66 D (B 0 77 D (X 0 LeafCert.inExtraK0))))) (P 0x71666058575149423f))),(B 0x6b5c59564a45433a39383634 59 (P 0x64615b5549) (B 0x49 66 (P 0x93625a42) (B 0x42 47 (P 0x33) (P 0x5a)))),(B 0x9d504c45444342 47 (P 0x585654) (B 0 59 (P 0x6f6a61) (B 0 66 (P 0x635a) (B 0 51 (B 0x5f 77 (B 0x585651 42 (P 0x4d) (B 0 44 (B 0 71 D (B 0 84 (P 0x48) (B 0 86 D (K 0)))) (P 0x4f))) (P 0x6e69)) (P 0x8f6e5f)))))]

theorem checkHp1_m12_29_99 : checkKAll (-12) (116) 29 99 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 99)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_99 = true := by rfl

def hp1Cert_m12_29_107 : List CertTree :=
[(B 0x4d4a48 84 (P 0x7166) (P 0x51)),(B 0x614847393534 84 (B 0x716f5133 66 (B 0x6862574541 44 D (B 0x4f 51 D (B 0 71 (P 0x46) (B 0 77 (P 0x3a) (B 0 86 (P 0x31) (X 0 LeafCert.inExtraK0)))))) (P 0x65574541)) D),(P 0x7c715f56504847),(B 0x48ad6f6055544a47443534332e2c 66 (B 0x6e69624541 44 D (B 0 71 (P 0x40) (B 0 59 (B 0x7151 77 (X 0 LeafCert.inExtraK0) (P 0x3a)) (B 0x7151 77 (P 0x3a) (X 0 LeafCert.inExtraK0))))) (P 0x534541)),(B 0x6b5647352e2c 84 (P 0x48ad816c60433f332a) D),(B 0x48454443 42 (P 0x66574d47) (B 0x47 51 (B 0x50 44 D (B 0 84 D (B 0x5751 47 (P 0x4c) (B 0 59 (B 0 66 D (B 0 77 (B 0 86 D (B 0 92 D (K 0))) (P 0x58))) (P 0x60))))) (P 0x5650)))]

theorem checkHp1_m12_29_107 : checkKAll (-12) (124) 29 107 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 107)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_107 = true := by rfl

def hp1Cert_m12_29_117 : List CertTree :=
[(P 0x4d4a474643),(B 0x464342403f 59 (P 0x54514945) (B 0x9560 51 D (B 0x49 66 (P 0x50) (B 0x58 47 (P 0x54) (B 0 84 (P 0x54) (P 0x54)))))),(P 0x514f46454342403f),(P 0x514f46454342403f),(B 0x4e474644433f 42 (P 0x40) (P 0x6556))]

theorem checkHp1_m12_29_117 : checkKAll (-12) (134) 29 117 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 117)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 117)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 117)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_117 = true := by rfl

def hp1Cert_m12_29_119 : List CertTree :=
[(B 0x4d473b3938353433312a 44 (P 0x54422b) (B 0x50432b 47 (P 0x69655c5a5440) (B 0x2e 51 (P 0x4844413d) (B 0 92 (P 0x37) (B 0x44 59 (P 0x4c4a413d3a) (B 0 86 (B 0xa99c5c55 66 (P 0x53) (P 0x70)) (B 0x5c4a 99 (P 0x42413d30) (B 0x3d 66 (B 0x6341 71 (B 0 77 (B 0 84 (P 0x3f) (X 0 LeafCert.inExtraK0)) (P 0x46)) (P 0x59)) (B 0x6341 71 (B 0 77 (B 0 84 (K 0) (P 0x51)) (P 0x58)) (P 0x6b)))))))))),(B 0x423b393835343331 51 (P 0x494432) (B 0x44 59 (P 0x67615852403a2e) (B 0x3a 47 (B 0xa39d6152402e 86 D (B 0x3d 66 (P 0x41) (B 0 71 D (B 0 77 D (P 0x46))))) (P 0x9d9a6152402e)))),(B 0x615a545243403b3a3938353433 86 (P 0x4f3d) (P 0x706a553d)),(P 0x48),(P 0x70615b52444342403b),(P 0x55444342),(B 0x5d4843 71 (B 0x6c 51 (B 0 66 D (B 0 77 (B 0 84 D (B 0 86 D (B 0 92 D (K 0)))) (P 0x58))) (P 0x44)) (P 0x9c6c))]

theorem checkHp1_m12_29_119 : checkKAll (-12) (136) 29 119 (Nat.land 0xa00808105020840808940024024000 (rangeMask 29 119)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_29_119 = true := by rfl

def hp0Cert_m12_29 : List (List CertTree) := [hp1Cert_m12_29_42,hp1Cert_m12_29_44,hp1Cert_m12_29_47,hp1Cert_m12_29_51,hp1Cert_m12_29_59,hp1Cert_m12_29_66,hp1Cert_m12_29_71,hp1Cert_m12_29_77,hp1Cert_m12_29_84,hp1Cert_m12_29_86,hp1Cert_m12_29_92,hp1Cert_m12_29_99,hp1Cert_m12_29_107,hp1Cert_m12_29_117,hp1Cert_m12_29_119]

theorem checkHp0_m12_29 : checkHp0Cert (-12) 0xa00808105020840808940024024000 29 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [42,44,47,51,59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_29 = true := by
  unfold hp0Cert_m12_29
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_29_119 ?_
  rfl

def hp1Cert_m12_42_44 : List CertTree :=
[]

theorem checkHp1_m12_42_44 : checkKAll (-12) (74) 42 44 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 44)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_44 = true := by rfl

def hp1Cert_m12_42_47 : List CertTree :=
[]

theorem checkHp1_m12_42_47 : checkKAll (-12) (77) 42 47 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 47)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_47 = true := by rfl

def hp1Cert_m12_42_59 : List CertTree :=
[]

theorem checkHp1_m12_42_59 : checkKAll (-12) (89) 42 59 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 59)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 59)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 59)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_59 = true := by rfl

def hp1Cert_m12_42_66 : List CertTree :=
[(P 0x6b6564),(P 0x69)]

theorem checkHp1_m12_42_66 : checkKAll (-12) (96) 42 66 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_66 = true := by rfl

def hp1Cert_m12_42_71 : List CertTree :=
[(P 0x5f5e59565554524f4d),(P 0x696764614b4a4947464341),(P 0x514f4d)]

theorem checkHp1_m12_42_71 : checkKAll (-12) (101) 42 71 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 71)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_71 = true := by rfl

def hp1Cert_m12_42_77 : List CertTree :=
[(B 0x6f63615c5a5855534f4d4b49 66 (P 0x51) (B 0x6a5f 51 D (B 0 71 (X 0x47 LeafCert.inExtraK0) (X 0x47 LeafCert.inExtraK0)))),(B 0x83726e6c6b6865625c55504d4c4a47413d3b3a38 59 (P 0x3f) (P 0x4840)),(P 0x5751504f4d),(P 0x8265638e6c6b62615553524d494341)]

theorem checkHp1_m12_42_77 : checkKAll (-12) (107) 42 77 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 77)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_77 = true := by rfl

def hp1Cert_m12_42_84 : List CertTree :=
[]

theorem checkHp1_m12_42_84 : checkKAll (-12) (114) 42 84 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 84)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (peelOutside (114) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_84 = true := by rfl

def hp1Cert_m12_42_86 : List CertTree :=
[(P 0x5e),(B 0x97615c5a56544b4a454340 71 (P 0x64595547) (P 0x6b645547)),(B 0x817d6e5c595652504a4743413b38 71 (P 0x4b493d) (P 0xa6726c6b553d)),(B 0x8381726c6b64615d5c5956524b4a474340 44 (P 0x49) (B 0 51 D (B 0 66 (P 0x4c) (K 0)))),(B 0x816e5c595652504a474341403b38 71 (P 0x554b493d) (B 0x726b69553d 66 (P 0x675446) (P 0x5a46)))]

theorem checkHp1_m12_42_86 : checkKAll (-12) (116) 42 86 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 86)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_86 = true := by rfl

def hp1Cert_m12_42_92 : List CertTree :=
[(B 0 84 (P 0x66) (P 0x60)),(P 0x5a),(B 0x685f5c5653504d4a4138322e2c 59 (P 0x51483f3a33) (B 0x9b8f6660 66 (P 0x5a) (P 0x6967))),(P 0x5a5150483c),(P 0x5d565453504d3f3d38),(B 0x6f6e5f5c5b5653504d49444140 66 (P 0x58) (P 0x635e5a)),(P 0x5c),(B 0x4ca35c53504e4a443834322c29 71 (P 0x5f5d56) (B 0x906b6455 84 (P 0x5e48) (P 0x8e6c)))]

theorem checkHp1_m12_42_92 : checkKAll (-12) (122) 42 92 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 92)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_92 = true := by rfl

def hp1Cert_m12_42_99 : List CertTree :=
[(B 0x5755 47 (P 0x54) (B 0 59 D (B 0 84 D (P 0x60)))),(P 0x57)]

theorem checkHp1_m12_42_99 : checkKAll (-12) (129) 42 99 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 99)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (peelOutside (129) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_99 = true := by rfl

def hp1Cert_m12_42_107 : List CertTree :=
[(B 0x55524d4a 99 (P 0x665751) (B 0x514f 84 (P 0x71) (P 0x60))),(B 0x613c352e29 99 (P 0x554947302b) (B 0x5a54524b45332b 66 (P 0x938d6863623b) (B 0x6963443b 77 (B 0x886b46 51 D (B 0 92 (P 0x32) (B 0x50 84 (P 0x3a) (B 0 86 (P 0x38) (B 0 71 (X 0x40 LeafCert.inExtraK0) (X 0x40 LeafCert.inExtraK0)))))) (P 0x4641)))),(B 0x9668594d4a494744413b3a 92 (P 0x5c563d) (B 0x56 86 (B 0x5543 66 D (P 0x6c5f)) (P 0xa6655f5c55))),(P 0x5753504f4d4a493d),(B 0x9f816c6b635d504f4d4b4a44 77 (P 0x46) (K 0x41)),(P 0x645f5e504f4d4c49474644),(P 0x51504f4d4a4945443d),(B 0x4d4a4947444140 77 (P 0x64635f5b4f) (P 0x91725f4c)),(P 0x665d5755514d33312e)]

theorem checkHp1_m12_42_107 : checkKAll (-12) (137) 42 107 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 107)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 107)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 107)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_107 = true := by rfl

def hp1Cert_m12_42_117 : List CertTree :=
[(P 0x5a4d4c),(B 0x4d4c4b4a474645 92 (B 0x50 77 (P 0x5f) (P 0x5a)) (P 0x6e50))]

theorem checkHp1_m12_42_117 : checkKAll (-12) (147) 42 117 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 117)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (peelOutside (147) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_117 = true := by rfl

def hp1Cert_m12_42_119 : List CertTree :=
[(B 0x554d4a494746434241 59 D (B 0x4c 47 (P 0x40) (B 0 51 (P 0x44) (B 0 66 (P 0x53) (B 0 71 D (B 0 84 (B 0 77 (B 0 86 (B 0 92 D (B 0 99 (P 0x4f) (K 0))) (P 0x5c)) (P 0x65)) (P 0x60))))))),(B 0x61544d47403b3837353433 44 (P 0x4241) (P 0x71665a4b4543)),(B 0x4d474441403b38 44 (P 0x48464543) (B 0x433d 66 (P 0x5953504a46) (B 0x5046 92 (P 0x6a696553) (B 0x9c53 59 (P 0x4c493f) (P 0x916a49))))),(P 0x614d4a),(B 0x62504d47 71 (P 0x8e706e634f4b) (P 0x635946)),(P 0x836867584f4d4b47),(P 0x5e4d),(P 0x4d),(P 0x554e49474644),(P 0x5f54504d49444140),(B 0x714d494742 44 (P 0x3f) (P 0x5143)),(P 0x4d3f)]

theorem checkHp1_m12_42_119 : checkKAll (-12) (149) 42 119 (Nat.land 0xa00808105020840808940024024000 (rangeMask 42 119)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 119)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 119)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_42_119 = true := by rfl

def hp0Cert_m12_42 : List (List CertTree) := [hp1Cert_m12_42_44,hp1Cert_m12_42_47,hp1Cert_m12_42_59,hp1Cert_m12_42_66,hp1Cert_m12_42_71,hp1Cert_m12_42_77,hp1Cert_m12_42_84,hp1Cert_m12_42_86,hp1Cert_m12_42_92,hp1Cert_m12_42_99,hp1Cert_m12_42_107,hp1Cert_m12_42_117,hp1Cert_m12_42_119]

theorem checkHp0_m12_42 : checkHp0Cert (-12) 0xa00808105020840808940024024000 42 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [44,47,51,59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_42 = true := by
  unfold hp0Cert_m12_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_47 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_42_119 ?_
  rfl

def hp1Cert_m12_44_84 : List CertTree :=
[(B 0x818072716c6961605a575248433f3936 66 (P 0x68624c4645) (P 0x635849464542)),(P 0x60565452504c4a),(B 0x8072706765978f716f615c524843 66 (P 0x6e58544c) (B 0x5b534c42 51 D (K 0))),(B 0x706e6a62605a5755504643 51 D (X 0 LeafCert.inExtraK0)),(P 0x5d595755504b4847433f),(B 0x7f6e6260524c4a 59 (P 0x57514f) (P 0x716f69665b57))]

theorem checkHp1_m12_44_84 : checkKAll (-12) (116) 44 84 (Nat.land 0xa00808105020840808940024024000 (rangeMask 44 84)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_44_84 = true := by rfl

def hp1Cert_m12_44_86 : List CertTree :=
[(B 0x6c5c56524a4843393834 59 (P 0x66615b595857554c49403f3a31) (B 0x7060573f 47 (B 0x6766625a594c31 66 D (P 0x6942)) (P 0x8e7167665954403a31)))]

theorem checkHp1_m12_44_86 : checkKAll (-12) (118) 44 86 (Nat.land 0xa00808105020840808940024024000 (rangeMask 44 86)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_44_86 = true := by rfl

def hp1Cert_m12_44_92 : List CertTree :=
[(B 0x716152392b 84 (P 0x5a58575333302a) D),(B 0x715f5652433b393735 84 (B 0x585733 59 D (P 0x66)) D),(B 0x6f60575653524c484443 66 (B 0x585450 59 D (B 0 71 (P 0x4f) (B 0 77 D (X 0 LeafCert.inExtraK0)))) (P 0x625f585450)),(B 0xb86b5c523b39342b 84 (P 0x544644422a) D)]

theorem checkHp1_m12_44_92 : checkKAll (-12) (124) 44 92 (Nat.land 0xa00808105020840808940024024000 (rangeMask 44 92)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_44_92 = true := by rfl

def hp1Cert_m12_44_99 : List CertTree :=
[(B 0x615d523930 86 (P 0x5b595755a9a69e9c906b5c5a4e383431) (B 0x5a3431 84 (P 0x5b58574f3f36) (B 0x7133 71 (B 0x7f6c6b68666457554b4843403f 51 (P 0x53) (B 0 66 (P 0x54) (B 0 77 D (B 0 92 (P 0x37) (X 0 LeafCert.inExtraK0))))) (B 0x847269676663589d9586644b4340 51 (B 0x5f 66 (P 0x48) (B 0 77 D (B 0 92 (X 0 LeafCert.inExtraK0) (P 0x2b)))) (P 0x57))))),(B 0x5d5651433d39373432302e 77 (B 0x6e41 66 (P 0x5f5045) (P 0x6a609e83695a585045)) (P 0x846360579e8e7d7c716e5f4941)),(B 0x66589e8f817f7271706f61605251433f3d3934 51 (B 0x5b53 66 (P 0x54) (B 0 77 D (X 0 LeafCert.inExtraK0))) (P 0x635b53)),(B 0x95887f727066635f574f9e695a5245433d 51 D (P 0x5041)),(B 0x95887f7270665f574f9e83695a5245433d 51 (B 0x41 59 D (B 0 71 (P 0x3f) (X 0 LeafCert.inExtraK0))) (P 0x6a41)),(P 0x848372706051a79e8f716f666152494543423d3934),(B 0x906b5c59524a4945 71 (P 0x4b) (B 0x646355 59 (P 0x5b574c) (P 0x5a574c))),(B 0x5d51433d39373432302e 86 (P 0x555331) (B 0x56 71 (P 0x605f58533f) (B 0x634f4840 84 (B 0x6a8f8e8860545342 59 D (P 0x33)) (B 0x8e876253 59 (P 0x57) (P 0x6057)))))]

theorem checkHp1_m12_44_99 : checkKAll (-12) (131) 44 99 (Nat.land 0xa00808105020840808940024024000 (rangeMask 44 99)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_44_99 = true := by rfl

def hp1Cert_m12_44_107 : List CertTree :=
[(P 0x615b5a5452),(B 0x5655504f494847 99 (B 0x5145 59 D (B 0 84 D (P 0x60))) (P 0x635751)),(B 0x806e625652484743 84 (B 0x6f6042 59 D (B 0x71 71 (P 0x46) (B 0 77 (P 0x49) (X 0 LeafCert.inExtraK0)))) D),(P 0x53525048474443),(B 0x966b5652484744 84 (P 0x65605742) D),(P 0x5652)]

theorem checkHp1_m12_44_107 : checkKAll (-12) (139) 44 107 (Nat.land 0xa00808105020840808940024024000 (rangeMask 44 107)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_44_107 = true := by rfl

def hp1Cert_m12_44_117 : List CertTree :=
[(P 0x6054514e4b494846454342403f3128),(B 0x866f54514e4b494846454342 99 (B 0x3d 66 D (B 0 77 D (P 0x5e))) (P 0x633d)),(P 0x5751504e4948464542),(P 0x514e4a49484645),(P 0x6057514f4e4b494845433f)]

theorem checkHp1_m12_44_117 : checkKAll (-12) (149) 44 117 (Nat.land 0xa00808105020840808940024024000 (rangeMask 44 117)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 117)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 117)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_44_117 = true := by rfl

def hp1Cert_m12_44_119 : List CertTree :=
[(P 0x554f),(B 0x56504f4a4948 92 (P 0x51) (P 0x8f5f)),(P 0x6762605b5853524c4a494443423d3a3835),(P 0x5a59534c4a4943423d),(P 0x5e),(P 0x4d4c49),(B 0x605d5753514c4a4944433d3a 86 (P 0x5c) (P 0x5c))]

theorem checkHp1_m12_44_119 : checkKAll (-12) (151) 44 119 (Nat.land 0xa00808105020840808940024024000 (rangeMask 44 119)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (-12))))) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) hp1Cert_m12_44_119 = true := by rfl

def hp0Cert_m12_44 : List (List CertTree) := [hp1Cert_m12_44_84,hp1Cert_m12_44_86,hp1Cert_m12_44_92,hp1Cert_m12_44_99,hp1Cert_m12_44_107,hp1Cert_m12_44_117,hp1Cert_m12_44_119]

theorem checkHp0_m12_44 : checkHp0Cert (-12) 0xa00808105020840808940024024000 44 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [47,51,59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_44 = true := by
  unfold hp0Cert_m12_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_44_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_44_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_44_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_44_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_44_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_44_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m12_44_119 ?_
  rfl

def hp0Cert_m12_47 : List (List CertTree) :=
[[(X 0x605f5e5b5958575552514f4c4b46 LeafCert.inExtraK0),(P 0x698f816f6b6864635d5b5a52514f4c4b4342),(B 0x716f605b5a5543423d3c36333130 66 (P 0x413f39) (B 0x6b45a665635f5753514b413a 71 (P 0x34) (K 0x3f)))],[(B 0x5b5957554a41aea9a7a3716c615c5a564e423c363331302a28 71 (P 0x4940) (P 0x654b40))],[(B 0x615f5a564b4a3c3b3733 66 (P 0x48) (P 0x8f6e54)),(B 0x726f6c66605a56534f4b4946 66 (B 0x50 71 (P 0x52) (B 0 77 D (X 0 LeafCert.inExtraK0))) (P 0x5750)),(B 0x977270615c5a5956544b49443c3a34333231 77 (P 0x5e5b4a37) (P 0x5e5b37))],[(B 0x6c63605d5a58514b42403c37333130 71 (P 0x3f) (B 0x6867 66 (P 0x695048) (B 0x7c71575048 84 (P 0x3a36) (B 0x6236 77 D (B 0 86 (P 0x34) (B 0 92 (P 0x2e) (X 0 LeafCert.inExtraK0))))))),(P 0x5957555452504c48),(X 0x6b676458575554524c LeafCert.inExtraK0),(P 0x5f5855545352514c454240),(B 0x7f726c61605d5a42403c 66 (P 0x504f463a) (B 0x706966635748 77 (B 0x6a5b53 71 (P 0x3f) (X 0 LeafCert.inExtraK0)) (P 0x453d))),(B 0x6b615c5a595756554c4a4841403c 84 (B 0x42 77 (P 0x49) (P 0x51)) (P 0x6542)),(B 0x5f56968671615d443c3b333130 66 (P 0x413a) (P 0x6557544f4b48423a))],[(P 0x665f9c96605a54524b494745443c3a33322e),(B 0x69686259544f4b4947 84 (B 0x716f45 71 (P 0x46) (B 0 77 (P 0x5f) (B 0 86 (P 0x43) (X 0 LeafCert.inExtraK0)))) D),(P 0x53504f4b4947)],[(P 0x5150),(P 0x51),(P 0x5150)],[(B 0x524b4a 77 (P 0x4c) (P 0x58)),(P 0x52),(B 0x524b4a 77 (P 0x4c) (P 0x5b58))]]

theorem checkHp0_m12_47 : checkHp0Cert (-12) 0xa00808105020840808940024024000 47 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [51,59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_47 = true := by rfl

def hp0Cert_m12_51 : List (List CertTree) :=
[[],[(P 0x4544)],[(P 0x727069675f5a595653504a45413d3b),(B 0x838171706e69675f5a59564a45413d3b 59 (P 0x4c4946) D),(P 0x5f42403f3d3b),(B 0x816b645f59565553434140 84 (P 0x6c60) D)],[(B 0x6f605d56534a48443937363534 84 (P 0x5142) (B 0x6e6a5f9671585742 66 (P 0x3a) (B 0 77 D (B 0 86 (P 0x38) (X 0 LeafCert.inExtraK0))))),(B 0x6e6a65595856514f4a48454442 66 (P 0x50) (X 0x4c LeafCert.inExtraK0)),(B 0x715f5d564a3937363534 86 (P 0x38) (B 0x4840 71 (P 0x6058573f33) (B 0x4f 66 (P 0x6e6a63625450) (B 0x63 77 (B 0x6a6058514241 59 D (B 0 84 (P 0x3a) (P 0x53))) (P 0x67655854514941)))))],[(B 0x5f595653504a47443d3b 71 (P 0x3f) (P 0x54)),(B 0x96726c635b585654494744 66 D (P 0x6e5f)),(B 0x59564e474441 77 (P 0x5a) (P 0x63)),(B 0x5f595653504a47443d3b 71 (P 0x3f) (P 0x54))],[(P 0x565251504f),(P 0x6e6463),(P 0x4e)]]

theorem checkHp0_m12_51 : checkHp0Cert (-12) 0xa00808105020840808940024024000 51 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [59,66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_51 = true := by rfl

def hp0Cert_m12_59 : List (List CertTree) :=
[[(K 0x9a8f706f6a696663615f5b5352514f494846454342413f3d),(K 0x6f6a69666563615f5b575352514f4c494846454342413f3d)],[(B 0x88817271706f6c676664615c5b59564e4948403f3d3634 66 (P 0x44) (P 0x8c63))],[(B 0x8e84716e67616052504948 84 (P 0x45) D),(P 0x62615f5e57565352),(P 0x5553464443)],[(B 0x7f6e605d5b585250413f3d3b 77 (P 0x5a) (P 0x6965)),(P 0x6f6a62605d5b5a585752),(P 0x7f7271706f6361605d52514843),(P 0x605654525048443f3d3b)],[(B 0x61524847 84 (B 0x716f5351 77 (B 0x57 86 (P 0x4f) (B 0 92 D (B 0 99 D (X 0 LeafCert.inExtraK0)))) (P 0x4c)) (P 0x715351)),(B 0x706a636157565250 84 (P 0x51) D),(P 0x53524a),(P 0x615857565550),(P 0x706a8569675f585652515049474441)],[(P 0x605e575452514f4e),(P 0x57),(P 0x605e575452514f4e)],[(B 0x625b59535251504c4a49433f 77 (P 0x5746) (P 0x8869)),(P 0x5e),(P 0x5c5b53524c4a49)]]

theorem checkHp0_m12_59 : checkHp0Cert (-12) 0xa00808105020840808940024024000 59 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [66,71,77,84,86,92,99,107,117,119] hp0Cert_m12_59 = true := by rfl

def hp0Cert_m12_66 : List (List CertTree) :=
[[(P 0x47444342),(K 0x6f696863605f5e595857545351504f4c484645444342)],[(P 0xa18c85706e6a68666562605f5c57564f4e4844403b)],[(B 0x966a7f6e6c5d594b4944 84 (P 0x514c) D),(B 0x66656462605e595450 77 D (X 0 LeafCert.inExtraK0)),(B 0x725a9d83827c6e6c68655c5552504e4441 77 (P 0x46) (P 0x5b564a))],[(P 0x61605f)],[(P 0x4b47),(B 0x706f6a68615e5b59 86 (P 0x55) (X 0 LeafCert.inExtraK0)),(P 0x5f5450),(P 0x514f)],[(P 0x59),(P 0x5e51504c4a49),(P 0x5c58535250),(P 0x3f)]]

theorem checkHp0_m12_66 : checkHp0Cert (-12) 0xa00808105020840808940024024000 66 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [71,77,84,86,92,99,107,117,119] hp0Cert_m12_66 = true := by rfl

def hp0Cert_m12_71 : List (List CertTree) :=
[[(P 0x655f52514c4b494846)],[(P 0x4e4b4a4948424140)],[(P 0x615f5d5a5855504c4b49),(P 0x5b595854504c4b49)],[(P 0x7b726e6c666463605554)],[(P 0x70645f4c4b47)],[(B 0x605d5a544e 86 (P 0x6b6463) (P 0x6a8b7255)),(P 0x6564605d5c5451),(P 0x605a)],[(P 0x5e)]]

theorem checkHp0_m12_71 : checkHp0Cert (-12) 0xa00808105020840808940024024000 71 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [77,84,86,92,99,107,117,119] hp0Cert_m12_71 = true := by rfl

def hp0Cert_m12_77 : List (List CertTree) :=
[[],[(P 0x5f5e5c5b5a595655524e4c4a4846)],[(P 0x5754)],[(P 0x6e69666461605d5b5453514f),(P 0x69635d5c5b5a),(P 0x5f5d5b5453514f)],[],[(P 0x6f6c6b6963605a54),(P 0x635f5a),(P 0x60)],[(P 0x6965615a5958),(P 0x61)]]

theorem checkHp0_m12_77 : checkHp0Cert (-12) 0xa00808105020840808940024024000 77 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [84,86,92,99,107,117,119] hp0Cert_m12_77 = true := by rfl

def hp0Cert_m12_84 : List (List CertTree) :=
[[],[(P 0x5c5a)],[(P 0x54)],[],[]]

theorem checkHp0_m12_84 : checkHp0Cert (-12) 0xa00808105020840808940024024000 84 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [86,92,99,107,117,119] hp0Cert_m12_84 = true := by rfl

def hp0Cert_m12_86 : List (List CertTree) :=
[[(P 0x5f56)],[(P 0x645f5e5b5a56)],[(P 0x6c6963)],[(P 0x5b5a59)]]

theorem checkHp0_m12_86 : checkHp0Cert (-12) 0xa00808105020840808940024024000 86 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [92,99,107,117,119] hp0Cert_m12_86 = true := by rfl

def hp0Cert_m12_92 : List (List CertTree) :=
[[],[],[]]

theorem checkHp0_m12_92 : checkHp0Cert (-12) 0xa00808105020840808940024024000 92 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [99,107,117,119] hp0Cert_m12_92 = true := by rfl

def hp0Cert_m12_99 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m12_99 : checkHp0Cert (-12) 0xa00808105020840808940024024000 99 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [107,117,119] hp0Cert_m12_99 = true := by rfl

def hp0Cert_m12_107 : List (List CertTree) :=
[]

theorem checkHp0_m12_107 : checkHp0Cert (-12) 0xa00808105020840808940024024000 107 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [117,119] hp0Cert_m12_107 = true := by rfl

def hp0Cert_m12_117 : List (List CertTree) :=
[]

theorem checkHp0_m12_117 : checkHp0Cert (-12) 0xa00808105020840808940024024000 117 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [119] hp0Cert_m12_117 = true := by rfl

def hp0Cert_m12_119 : List (List CertTree) :=
[]

theorem checkHp0_m12_119 : checkHp0Cert (-12) 0xa00808105020840808940024024000 119 (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) [] hp0Cert_m12_119 = true := by rfl

def treeCert_m12 : List (List (List CertTree)) := [hp0Cert_m12_14,hp0Cert_m12_17,hp0Cert_m12_26,hp0Cert_m12_29,hp0Cert_m12_42,hp0Cert_m12_44,hp0Cert_m12_47,hp0Cert_m12_51,hp0Cert_m12_59,hp0Cert_m12_66,hp0Cert_m12_71,hp0Cert_m12_77,hp0Cert_m12_84,hp0Cert_m12_86,hp0Cert_m12_92,hp0Cert_m12_99,hp0Cert_m12_107,hp0Cert_m12_117,hp0Cert_m12_119]

theorem checkTree_m12 : checkForSCert (-12) (inExtraK0 (-12)) (inExtra (-12)) (inLoss (-12)) treeCert_m12 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-12 : Int))) = 0xa00808105020840808940024024000 := by rfl
  have hA : (Nat.land 0xa00808105020840808940024024000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0xa00808105020840808940024024000 = [14,17,26,29,42,44,47,51,59,66,71,77,84,86,92,99,107,117,119] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m12
  refine checkForSCertLoop_cons checkHp0_m12_14 ?_
  refine checkForSCertLoop_cons checkHp0_m12_17 ?_
  refine checkForSCertLoop_cons checkHp0_m12_26 ?_
  refine checkForSCertLoop_cons checkHp0_m12_29 ?_
  refine checkForSCertLoop_cons checkHp0_m12_42 ?_
  refine checkForSCertLoop_cons checkHp0_m12_44 ?_
  refine checkForSCertLoop_cons checkHp0_m12_47 ?_
  refine checkForSCertLoop_cons checkHp0_m12_51 ?_
  refine checkForSCertLoop_cons checkHp0_m12_59 ?_
  refine checkForSCertLoop_cons checkHp0_m12_66 ?_
  refine checkForSCertLoop_cons checkHp0_m12_71 ?_
  refine checkForSCertLoop_cons checkHp0_m12_77 ?_
  refine checkForSCertLoop_cons checkHp0_m12_84 ?_
  refine checkForSCertLoop_cons checkHp0_m12_86 ?_
  refine checkForSCertLoop_cons checkHp0_m12_92 ?_
  refine checkForSCertLoop_cons checkHp0_m12_99 ?_
  refine checkForSCertLoop_cons checkHp0_m12_107 ?_
  refine checkForSCertLoop_cons checkHp0_m12_117 ?_
  refine checkForSCertLoop_cons checkHp0_m12_119 ?_
  rfl

def hp1Cert_m10_15_39 : List CertTree :=
[]

theorem checkHp1_m10_15_39 : checkKAll (-10) (44) 15 39 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 39)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_39 = true := by rfl

def hp1Cert_m10_15_42 : List CertTree :=
[]

theorem checkHp1_m10_15_42 : checkKAll (-10) (47) 15 42 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 42)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_42 = true := by rfl

def hp1Cert_m10_15_54 : List CertTree :=
[(P 0x72706d6764615e5b574f4c),(P 0x6c6964615e5b58574f),(P 0x63605e5d5b58),(P 0x706d6c64615b5857)]

theorem checkHp1_m10_15_54 : checkKAll (-10) (59) 15 54 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 54)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_54 = true := by rfl

def hp1Cert_m10_15_57 : List CertTree :=
[(P 0x64615e5b),(B 0x615e5b5755 39 (P 0x6d6463) (P 0x706d6463))]

theorem checkHp1_m10_15_57 : checkKAll (-10) (62) 15 57 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_57 = true := by rfl

def hp1Cert_m10_15_60 : List CertTree :=
[(P 0x5e),(B 0x5e 42 (P 0x6d6964) (P 0x6964)),(P 0x5e),(P 0x6c69645b),(P 0x5e),(B 0x5e5b575552 42 (P 0x706d676661) (B 0x5a 24 (P 0x706d69) (B 0x6d 21 (P 0x8764) (B 0x67 54 D (B 0x4e 39 (X 0x5d LeafCert.inExtraK0) (P 0x705d))))))]

theorem checkHp1_m10_15_60 : checkKAll (-10) (65) 15 60 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_60 = true := by rfl

def hp1Cert_m10_15_81 : List CertTree :=
[(B 0x5b55524f4c484643423d 24 D (B 0x67646145 39 (P 0x54) (B 0 57 (P 0x5a) (P 0x4e)))),(B 0x54514f4e4c4b48 60 (B 0x6052 39 (B 0 57 (P 0x5e) (P 0x55)) (P 0x6a)) (P 0x696052)),(P 0x5b5a54524f)]

theorem checkHp1_m10_15_81 : checkKAll (-10) (86) 15 81 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_81 = true := by rfl

def hp1Cert_m10_15_84 : List CertTree :=
[(B 0x615e58524f4c49433d3c3733312e 24 (P 0x4e45423f) (B 0x5b36 60 (P 0x7f6a67644b) (B 0xa9a6704b 39 D (P 0x5d4e)))),(B 0x9c5855524f433d3c3a373631 60 (B 0x736457 39 (P 0x5b3f) (P 0x705b)) (P 0x73726d6764615e5748)),(P 0x645e5b524f4c4b4843),(P 0x7c726d675e524f4c4b4843),(P 0x8a6c6a614f4c4b48),(P 0x87726d675e524c4b4843),(P 0x57524f4c4b4843),(P 0x5b58965e574f4c)]

theorem checkHp1_m10_15_84 : checkKAll (-10) (89) 15 84 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 84)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 84)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_84 = true := by rfl

def hp1Cert_m10_15_87 : List CertTree :=
[(P 0x5e5b52514f4c4b494843),(B 0x4c403f37 21 (P 0x5b52514f4e4948) (B 0x4943423d3c 39 (P 0x5452514f4e4b48) (B 0x4f 54 (P 0x615b58544e) (B 0x58544e 57 (P 0x5a554b45) (B 0x61 60 (B 0x5b 42 (P 0x6452) (X 0x5752 LeafCert.inExtraK0)) (P 0x96725b)))))),(B 0x4f4c 21 D (P 0x5b58555251)),(P 0x8582696460524f4c49),(P 0x61554c),(P 0x7370696460524f49),(P 0x5855524f4c4b494843),(B 0x5e5b5855524f4c4943403d3a37 81 (B 0 21 (P 0x6142) (P 0x6142)) (P 0x61a070))]

theorem checkHp1_m10_15_87 : checkKAll (-10) (92) 15 87 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 87)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_87 = true := by rfl

def hp1Cert_m10_15_96 : List CertTree :=
[(B 0x3d393734312e 81 (B 0x614f4c4340 60 (P 0x5a585552) (P 0x705a)) (B 0 24 (B 0x52a39d4ca8a5614f46 84 (B 0x5b 39 D (B 0 87 (P 0x4e) (P 0x3f))) (P 0x42)) (B 0x36 87 (P 0x9c96935a4e49484542403f) (B 0x4c4940 84 (B 0 39 (B 0x553f3c 42 (P 0x615e584f4842) (P 0x605e584f4842)) (B 0x554f453f 60 (P 0x5bac8e6a694b) (P 0x6a615b5a4b))) (B 0xac96615b58554f4333 39 (P 0x3f) (P 0x6445)))))),(B 0xa34e403f3c39 84 (B 0x5855514c433a 60 (P 0x6964) (P 0x6964)) (B 0x514c4843 60 (P 0x8d69605a) (B 0x60 42 (P 0x5249) (P 0x575452)))),(P 0x4c),(B 0x4f4c48433d3c39 24 (P 0x696157544b) (B 0x5e37 60 (P 0x6a69615b5a4b) (P 0x615b5a54524b))),(B 0xb1433d3a39 24 (P 0x4f9c5545) (B 0x584c403c 39 (B 0x6745 60 (P 0x7c7673645b) (P 0x7370645b)) (P 0x886754514f453f))),(B 0xa3514e403f3c39 39 (P 0x524f4c4643) (B 0x8e5d54 42 (P 0x6d5749) (B 0x4f4c49 60 (B 0x52 57 D (B 0 54 (P 0x55) (B 0 81 D (B 0 84 (P 0x3a) (X 0 LeafCert.inExtraK0))))) (P 0x6052))))]

theorem checkHp1_m10_15_96 : checkKAll (-10) (101) 15 96 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 96)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_96 = true := by rfl

def t_m10_15_102_0 : CertTree := (B 0x3d3734 81 (P 0x4f4c4b49464342) (B 0x4b 87 (P 0x5e5b55524f4c4946433a) (B 0x423c 24 (P 0x5e5b524f4c494643403a) (B 0x463a36 39 (P 0x6c6458554f) (B 0x4f49 54 (P 0x6354) (P 0x645854))))))
theorem ct_m10_15_102_0 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 21 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_102_0 = true := by rfl
def t_m10_15_102_1 : CertTree := (B 0x281f 21 (B 0x3d3a37 81 (P 0x9f9694915a4f46423f3c) (B 0x55524f4b4642 54 (P 0x615854) (P 0x574eaca961))) (B 0x342e 81 (B 0x3d332a 87 (P 0x4b494643423736) (B 0x3c2d 39 (P 0x676455524f494640) (B 0x493f36 42 (P 0x645755544e4b4542) (B 0 57 (B 0 54 (P 0x6963615a54514f) (P 0x978e736764614f4e)) (P 0x6454a6a39d9a918e67))))) (B 0x463d 87 (B 0x4937333124 39 (B 0xbb8d6d6a55524f4c4340 54 (P 0x5e543c) (P 0x543c)) (B 0 60 (B 0x70 54 (P 0x8b82693cbb735b4f4e4c) (B 0x4e9c6a584f3c 57 (P 0x554b) (P 0x5e5d554b))) (P 0x5e4ebb648d6d6a4ca5999693908770))) (B 0x373324 39 (B 0xb26a5b4c43b7ae55524f4940 84 (P 0x6d6c645e2d27) (P 0x6d542d27)) (B 0x492d 54 (B 0x614f3c 57 (P 0x6d6a66645d5b58553a31) (B 0x665d 60 (P 0x5554524b) (B 0xb7695b55 42 (P 0x5145434239) (B 0x9c6c6a604342 84 (P 0x3027) (X 0x27 LeafCert.inExtraK0))))) (B 0x736a614f4e453c 57 (B 0x6c67 60 (P 0x605e) (P 0x5752)) (B 0 60 (P 0x5a575552) (P 0x605b575552))))))))
theorem ct_m10_15_102_1 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 24 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_102_1 = true := by rfl
def t_m10_15_102_2 : CertTree := (B 0x34ba464031 21 (P 0x7e7055524f4e4b49433d393736) (B 0x4eb29c8d7055524f49433d3733 54 (P 0x3c) (P 0x5445)))
theorem ct_m10_15_102_2 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 39 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_102_2 = true := by rfl
def t_m10_15_102_3 : CertTree := (B 0x51463a393431 21 (P 0x5b55524f4c4b49433d3736) (P 0x876d6755524f4e4948433d3736))
theorem ct_m10_15_102_3 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 42 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_102_3 = true := by rfl
def t_m10_15_102_4 : CertTree := (P 0x63615d58544f4e4c46433d)
theorem ct_m10_15_102_4 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 54 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_102_4 = true := by rfl
def t_m10_15_102_5 : CertTree := (P 0x4942)
theorem ct_m10_15_102_5 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 57 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_102_5 = true := by rfl
def t_m10_15_102_6 : CertTree := (P 0x4f4c49464342)
theorem ct_m10_15_102_6 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 60 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_102_6 = true := by rfl
def t_m10_15_102_7 : CertTree := (B 0x463f3d3a34 42 (P 0x6d69484542) (B 0x57 21 (P 0x4c4b48) (B 0x5a544c433c 54 (P 0x584b45) (B 0 39 (B 0xb24e49 57 (B 0x63 60 (K 0) (P 0x48)) (P 0x7263)) (B 0x4936 57 (B 0 60 (P 0x5b4b48) (X 0x635e LeafCert.inExtraK0)) (P 0x887873))))))
theorem ct_m10_15_102_7 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 81 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_102_7 = true := by rfl
def t_m10_15_102_8 : CertTree := (B 0x3a3128 21 (B 0xb5554f433d39372e 39 (B 0x966436 42 (P 0x4c4b484530) (P 0x6aa29f604b48)) (P 0xa2965e58492d)) (B 0x372e 81 (B 0xa3a09d69575446423f3d3c332a 54 D (P 0x58)) (B 0x463d33 39 (B 0x55524f4943 54 (P 0x3c) (B 0x846a5d4e 42 (P 0x4c) (B 0 57 (B 0 60 (K 0) (P 0x5b)) (P 0x6d)))) (B 0x49362d 54 (B 0x7361584f3c 42 (P 0x4e48454339) (P 0x8566544e4c4330)) (B 0xa96a614f4e453c 42 (B 0x4843 57 (P 0x6c67) (B 0x67 60 (P 0x5552) (P 0x5752))) (P 0x514c4843))))))
theorem ct_m10_15_102_8 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 84 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_102_8 = true := by rfl
def t_m10_15_102_9 : CertTree := (B 0x373128 21 (B 0x55524f4c4946433d3a342e 81 (P 0x73706a615b4b39) (P 0x2a)) (B 0x4946342e 81 (P 0x55524f4c433d3c3a332a) (B 0x3d33 54 (P 0x847c6d6a66aca5999361584c) (B 0x9c583c 42 (B 0x434239 39 (P 0x524e4540) (P 0x5a544e4845)) (P 0x6d6a66999693877043)))))
theorem ct_m10_15_102_9 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 87 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_102_9 = true := by rfl
def t_m10_15_102_10 : CertTree := (B 0x423d3c393734 81 (P 0x5a524c4b494643) (P 0x5a57554b46))
theorem ct_m10_15_102_10 : checkOneKTree (-10) (107) 15 102 0x41009200001240048001208000 0x40000000000000000000008000 0x20180c325860a4c908964224804 96 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_102_10 = true := by rfl
def hp1Cert_m10_15_102 : List CertTree := [t_m10_15_102_0,t_m10_15_102_1,t_m10_15_102_2,t_m10_15_102_3,t_m10_15_102_4,t_m10_15_102_5,t_m10_15_102_6,t_m10_15_102_7,t_m10_15_102_8,t_m10_15_102_9,t_m10_15_102_10]

theorem checkHp1_m10_15_102 : checkKAll (-10) (107) 15 102 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 102)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_102 = true := by
  have hPc : (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 102)) = 0x41009200001240048001208000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) = 0x40000000000000000000008000 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (-10))))) = 0x20180c325860a4c908964224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m10_15_102
  refine checkKAll_of_dirs (cs1 := [t_m10_15_102_6,t_m10_15_102_7,t_m10_15_102_8,t_m10_15_102_9,t_m10_15_102_10]) (aBits := [21,24,39,42,54,57]) (bBits := [60,81,84,87,96]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m10_15_102_0 ?_; refine checkKDirList_cons_tree ct_m10_15_102_1 ?_; refine checkKDirList_cons_tree ct_m10_15_102_2 ?_; refine checkKDirList_cons_tree ct_m10_15_102_3 ?_; refine checkKDirList_cons_tree ct_m10_15_102_4 ?_; refine checkKDirList_cons_tree ct_m10_15_102_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m10_15_102_6 ?_; refine checkKDirList_cons_tree ct_m10_15_102_7 ?_; refine checkKDirList_cons_tree ct_m10_15_102_8 ?_; refine checkKDirList_cons_tree ct_m10_15_102_9 ?_; refine checkKDirList_cons_tree ct_m10_15_102_10 ?_; rfl

def t_m10_15_105_0 : CertTree := (B 0xb13d3a34 81 (P 0x5a494643) (B 0 39 (B 0x494643 54 D (P 0x6a63)) (B 0 60 (B 0x58524f4946a59d70 84 (B 0x42 42 (B 0 54 D (B 0 57 (P 0x5d) (P 0x57))) (P 0x48)) (P 0x5b42)) (B 0 96 (B 0x4baca5a29f615a4f 24 (P 0x4536) (B 0 87 (P 0x4e3f) (B 0x5b45 54 D (P 0x54)))) (B 0x4f 57 (P 0x4c4946a5614b) (B 0xa6a061 24 (P 0x4b49454340) (P 0x4c49a54b45)))))))
theorem ct_m10_15_105_0 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 21 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_105_0 = true := by rfl
def t_m10_15_105_1 : CertTree := (B 0x4b3d3c 39 (P 0x5d4f4c4845423f) (B 0 81 (P 0x49484645423f) (B 0x4f4645 87 (B 0x40 42 (P 0x57545248) (B 0x49 84 (B 0x55514342 54 (P 0x54) (B 0 57 (B 0 60 D (X 0 LeafCert.inExtraK0)) (P 0x57))) (P 0x9188734c42))) (P 0x57544e42403f))))
theorem ct_m10_15_105_1 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 24 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_105_1 = true := by rfl
def t_m10_15_105_2 : CertTree := (B 0x674643423d3c 60 (P 0x907064) (P 0x9070))
theorem ct_m10_15_105_2 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 39 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_105_2 = true := by rfl
def t_m10_15_105_3 : CertTree := (P 0x49)
theorem ct_m10_15_105_3 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 54 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_105_3 = true := by rfl
def t_m10_15_105_4 : CertTree := (B 0x4643423d3c 24 (P 0x48) (B 0x543f37 57 (P 0x4e48) (P 0x584948)))
theorem ct_m10_15_105_4 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 81 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_105_4 = true := by rfl
def t_m10_15_105_5 : CertTree := (B 0x423d 24 (B 0x514e 54 (P 0x9d9c6a6055) (P 0x9d55)) (B 0x4c3f3c37 42 (P 0x52514b494839) (B 0x49 54 (P 0x555451) (B 0x6c51 57 (B 0x908a726d 39 (B 0x4e 81 (P 0x36) (B 0 60 (X 0 LeafCert.inExtraK0) (P 0x60))) (P 0x4e)) (B 0xa56d5848 81 (P 0x605e) (P 0x7363))))))
theorem ct_m10_15_105_5 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 84 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_105_5 = true := by rfl
def t_m10_15_105_6 : CertTree := (B 0x3d34 24 (P 0x58554e4b49464340) (B 0x5b5855494643403f3c37 57 (P 0x4c42) (P 0x9782694e)))
theorem ct_m10_15_105_6 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 87 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_105_6 = true := by rfl
def t_m10_15_105_7 : CertTree := (B 0x3d3c 39 (P 0x524f4c4b4845423f) (B 0 87 (P 0x4f4c4b494643b1694e403f) (B 0xb19d4f4c403f 60 (P 0x64635b) (P 0x58a59669))))
theorem ct_m10_15_105_7 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 96 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_105_7 = true := by rfl
def t_m10_15_105_8 : CertTree := (B 0x312e2825 96 (B 0x483f3cb5b239 54 (P 0x55514e4b4542) (B 0 57 (P 0x5857514e4b42) (B 0 87 (B 0x4643 39 (B 0x645d 21 (P 0x42) (P 0x4b)) (P 0x5d)) (B 0 21 (B 0x34 24 (B 0x46b1ab4b45403a 42 (P 0x66) (B 0 60 (P 0x6c) (B 0 81 (P 0x5e5a) (B 0 39 (P 0x635d) (B 0 84 (P 0x51) (X 0 (LeafCert.neither [44] [(50,[(-55,1)])] [50] [[(44,1),(47,-1),(50,2),(51,1),(54,-1),(57,2),(59,1),(66,1)]] 0 1 [(-55,2)]))))))) (P 0x4c4b4643403d3a37)) (B 0x423d34 39 (P 0x645d524f) (P 0x9f9c9a965d)))))) (B 0x2a 87 (B 0x4f46433d3a37342d 54 (P 0x645e5b5854524c49) (B 0 21 (B 0 81 (P 0x3faca69693615a30) (B 0x61 42 (P 0x483930) (B 0 84 (P 0xa09d6652ac5e5833) (P 0x48b5a6675e)))) (B 0x493c3324 24 (P 0x4e4c3f36) (B 0x554c3f36 39 D (B 0 81 D (P 0x54)))))) (B 0 24 (B 0xab40 60 (B 0xb2a9554f4caea5a2695a52 21 (P 0x33) (P 0x5b51)) (B 0 21 (B 0x3a34 81 (P 0x998d615a524e483f3c3633) (P 0x55524c4bb2aca9a5a299615a)) (P 0x5b51a29f9993694e3f3c37363433))) (B 0x3f302d27 21 (B 0x3d3a34 84 (P 0xb5ac67615855524f4c464337) (B 0 39 (B 0x5855524f4c46433733 57 (B 0x48 42 (P 0x5d) (B 0 81 (P 0x39) (P 0x36))) (P 0x6348)) (B 0 81 (B 0x5a433633 54 (P 0x5446423c) (P 0x5b5857555445)) (B 0x4636 42 (P 0x4f4e4c4b48453c3933) (B 0xac524f4c 57 (B 0x8767664948 54 D (B 0 60 (X 0 LeafCert.inExtraK0) (P 0x4e))) (P 0x946d67574948)))))) (B 0x4f3d3c3a3736343324 39 (P 0x5d4e4b484542) (P 0x8b644e))))))
theorem ct_m10_15_105_8 : checkOneKTree (-10) (110) 15 105 0x241009200001240048001208000 0x200000000000000000000008000 0x110c325860a4c908964224000 102 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_105_8 = true := by rfl
def hp1Cert_m10_15_105 : List CertTree := [t_m10_15_105_0,t_m10_15_105_1,t_m10_15_105_2,t_m10_15_105_3,t_m10_15_105_4,t_m10_15_105_5,t_m10_15_105_6,t_m10_15_105_7,t_m10_15_105_8]

theorem checkHp1_m10_15_105 : checkKAll (-10) (110) 15 105 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 105)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_105 = true := by
  have hPc : (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 105)) = 0x241009200001240048001208000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) = 0x200000000000000000000008000 := by rfl
  have hRem : (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 105)) (-10))))) = 0x110c325860a4c908964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m10_15_105
  refine checkKAll_of_dirs (cs1 := [t_m10_15_105_4,t_m10_15_105_5,t_m10_15_105_6,t_m10_15_105_7,t_m10_15_105_8]) (aBits := [21,24,39,42,54,57]) (bBits := [81,84,87,96,102]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m10_15_105_0 ?_; refine checkKDirList_cons_tree ct_m10_15_105_1 ?_; refine checkKDirList_cons_tree ct_m10_15_105_2 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m10_15_105_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_tree ct_m10_15_105_4 ?_; refine checkKDirList_cons_tree ct_m10_15_105_5 ?_; refine checkKDirList_cons_tree ct_m10_15_105_6 ?_; refine checkKDirList_cons_tree ct_m10_15_105_7 ?_; refine checkKDirList_cons_tree ct_m10_15_105_8 ?_; rfl

def t_m10_15_117_0 : CertTree := (B 0x3428 96 (B 0x3a37312e 81 (B 0x5a433d 60 D (P 0x69)) (B 0 24 (B 0xab4f46434030 60 (B 0x5a 42 (B 0 57 D (P 0x57)) (P 0x42)) (P 0x705a)) (B 0x30 102 (B 0x46 60 (P 0x524f4c433d3c36) (P 0xa39c705a)) (B 0xacaba5524f4c4636 60 D (P 0x5a))))) (B 0 102 (B 0x3a37312e2b 105 (B 0x492a 81 (P 0x5a3d) (B 0 24 (B 0x4f4c46434030 39 (P 0x96553f) (B 0 87 (B 0 54 (P 0x6c) (P 0x5d)) (P 0xa95b45))) (B 0x463c30 60 (B 0x4c36 39 (P 0xb54f) (P 0x4f3f)) (P 0xb2a59c99965a)))) (B 0xaba24943 24 (P 0x5e5b5855524f4c4030) (B 0x3027 39 (B 0x4f 84 (P 0x5e5b583f) (P 0xbbb5b29c4e3f)) (P 0x55524c36bbb54f)))) (B 0x2d 24 (B 0x312b 87 (B 0xab4f4643403a372e27 105 (P 0x452a) (P 0x5b524c4930)) (B 0 39 (B 0xab4f4643403a372e 54 (P 0x5e5b544e4c3c) (P 0x9c84734e)) (B 0x40 105 (B 0x37302a 54 (P 0x915d4e3f3c3a3633) (B 0 57 (P 0x524c433dbaae4e453f) (B 0 42 (B 0 84 (B 0x4e493a 60 (P 0x4845423c36) (P 0x6d66605b)) (P 0xb2aeaca66d6748)) (P 0x453faeacaba09d524942)))) (B 0x3c3a33302e 57 (P 0x5a54524e3627) (B 0xb252 84 (P 0x4c46433f3d37) (P 0x5e5b4c433db1513f)))))) (B 0x37312b27 105 (B 0x3c36302a 81 (B 0x4b48453f33 39 (P 0x4e463a) (P 0x58463a)) (B 0x4b 87 (B 0x6a5a48453f33 39 (P 0x54) (P 0x3a)) (B 0 39 (P 0x55a5a35baea24f4c40) (B 0x46453f3a 60 (P 0x5b5a) (B 0x5a 54 (P 0x4e3d) (P 0x48b555)))))) (B 0x33302e 84 (P 0x87846d5e584c4946433a) (B 0 42 (B 0x48423c36 39 (P 0x4b45433f3a) (P 0x826d433f3a)) (B 0x43 57 (B 0x523f3d 39 (P 0x5a584c3a) (P 0x5a4c3a36)) (B 0x52 39 (P 0x978e674c3f3a36) (B 0xab3f3a36 81 (P 0x544846) (P 0x5e514f4846))))))))))
theorem ct_m10_15_117_0 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 21 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_117_0 = true := by rfl
def t_m10_15_117_1 : CertTree := (B 0x342b28221f 102 (B 0x4f4643403d3a37312e24 105 (P 0x332a) (B 0x21 42 (P 0x4239302d) (B 0x30 57 (B 0x5e5b55524c 39 (P 0x36) (B 0 60 D (B 0 81 D (P 0x5a)))) (B 0 84 (B 0xc16d5e51 81 (P 0x877048) (B 0xb24c48 96 (P 0x2a) (P 0x5a))) (B 0x6d5e 39 (P 0x5b554c3f) (P 0x9c553f)))))) (B 0x3124 39 (B 0x4f4c4643403d3a372e2d 57 (P 0x6c64c15b5552) (B 0 84 (P 0xb2a996936c5e) (B 0x3f36 42 (P 0x575548) (B 0x6d30 60 (P 0x4227) (B 0x9372 54 D (P 0x5d)))))) (B 0x3a 105 (B 0x3633302e2d2a 54 (B 0x544e4b45423f3c 42 (P 0x3d) (B 0 57 (B 0 81 D (B 0 60 (P 0x4f) (B 0 84 (B 0 87 (B 0 96 (P 0x37) (X 0 LeafCert.inExtraK0)) (P 0x49)) (P 0x43)))) (P 0x5e))) (B 0 87 (P 0x55544e4b45423f3c) (B 0xa9554e 96 (P 0x4bb1aca35a40) (B 0x45403c37 42 (P 0x423d) (P 0x543d))))) (B 0x2e2d21 96 (B 0x3f3c3633302a27 87 (P 0x9d9469554e45) (P 0x7370b15a554540)) (B 0x37 87 (B 0x55403327 54 (B 0 57 (B 0x453c36 84 (P 0x5a4c43) (P 0x48433f)) (P 0x9a998d73)) (P 0x6d5d5b524f4c493c)) (B 0x55524033 54 (P 0xc1a5a3a25d5b4c493c) (B 0x453c 42 (P 0xc16d5b4c46433d30) (B 0xc130 60 (P 0x7f6a5b4e) (P 0x72695b4e)))))))))
theorem ct_m10_15_117_1 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 24 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_117_1 = true := by rfl
def t_m10_15_117_2 : CertTree := (B 0x3a3734312e 87 (B 0xab554f4c46434033 42 (P 0x6a676630) (P 0x676630)) (B 0x5533 54 (P 0x4645433d3c) (B 0x453c 60 (B 0x6a4f4e 57 (P 0x6d614c) (P 0x7370544c)) (P 0xab8d847c7370524f4e))))
theorem ct_m10_15_117_2 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 39 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_117_2 = true := by rfl
def t_m10_15_117_3 : CertTree := (B 0x523a373431 81 (P 0x45423f) (B 0x4639 84 (P 0x675a58574843) (B 0xab6d67584336 54 D (P 0x66))))
theorem ct_m10_15_117_3 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 42 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_117_3 = true := by rfl
def t_m10_15_117_4 : CertTree := (P 0x4645433d)
theorem ct_m10_15_117_4 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 54 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_117_4 = true := by rfl
def t_m10_15_117_5 : CertTree := (P 0x43)
theorem ct_m10_15_117_5 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 57 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_117_5 = true := by rfl
def t_m10_15_117_6 : CertTree := (B 0x58433d3a37 54 (P 0x4c4948453c) (P 0x9c856d6c67663c))
theorem ct_m10_15_117_6 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 84 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_117_6 = true := by rfl
def t_m10_15_117_7 : CertTree := (P 0x4f4c4643403d3a3734)
theorem ct_m10_15_117_7 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 87 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_117_7 = true := by rfl
def t_m10_15_117_8 : CertTree := (B 0x3c 42 (P 0x665a545251484542) (B 0x523d 54 (P 0x9a614c49) (B 0 57 (P 0x4ba9a07261514c) (B 0x614c 81 (P 0x4643) (P 0x4b4846)))))
theorem ct_m10_15_117_8 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 96 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_117_8 = true := by rfl
def t_m10_15_117_9 : CertTree := (B 0x46433d3a3734312e2b2827 42 (P 0x423930) (B 0x30 96 (B 0x523c2a 81 D (P 0x5a4b)) (B 0 57 (P 0x938d8a61514c) (B 0 81 (P 0x4b39) (B 0 84 (P 0x57a99c996d5e5848) (B 0 60 (P 0x8a70605a4c4b) (B 0x995e5a 87 (P 0x3c) (B 0x9c6a5b 39 (B 0x36 54 (P 0x45) (P 0x54)) (P 0x5536)))))))))
theorem ct_m10_15_117_9 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 102 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_117_9 = true := by rfl
def t_m10_15_117_10 : CertTree := (B 0x343330 57 (P 0x54514b4845423f3c36) (B 0 87 (P 0x403f3c36) (B 0 102 (P 0x995855494645433d3a37) (B 0x453631 42 (P 0x51494643423d) (B 0x525142 81 (P 0x645e57) (B 0x9d57 96 (P 0x3f3c37) (B 0x37 39 (P 0x73703a) (P 0x543f3a))))))))
theorem ct_m10_15_117_10 : checkOneKTree (-10) (122) 15 117 0x200241009200001240048001208000 0x200000000000000000000000008000 0x20190c325860a4c908964220000 105 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_117_10 = true := by rfl
def hp1Cert_m10_15_117 : List CertTree := [t_m10_15_117_0,t_m10_15_117_1,t_m10_15_117_2,t_m10_15_117_3,t_m10_15_117_4,t_m10_15_117_5,t_m10_15_117_6,t_m10_15_117_7,t_m10_15_117_8,t_m10_15_117_9,t_m10_15_117_10]

theorem checkHp1_m10_15_117 : checkKAll (-10) (122) 15 117 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 117)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_117 = true := by
  have hPc : (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 117)) = 0x200241009200001240048001208000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) = 0x200000000000000000000000008000 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (-10))))) = 0x20190c325860a4c908964220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m10_15_117
  refine checkKAll_of_dirs (cs1 := [t_m10_15_117_6,t_m10_15_117_7,t_m10_15_117_8,t_m10_15_117_9,t_m10_15_117_10]) (aBits := [21,24,39,42,54,57,60]) (bBits := [81,84,87,96,102,105]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m10_15_117_0 ?_; refine checkKDirList_cons_tree ct_m10_15_117_1 ?_; refine checkKDirList_cons_tree ct_m10_15_117_2 ?_; refine checkKDirList_cons_tree ct_m10_15_117_3 ?_; refine checkKDirList_cons_tree ct_m10_15_117_4 ?_; refine checkKDirList_cons_tree ct_m10_15_117_5 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m10_15_117_6 ?_; refine checkKDirList_cons_tree ct_m10_15_117_7 ?_; refine checkKDirList_cons_tree ct_m10_15_117_8 ?_; refine checkKDirList_cons_tree ct_m10_15_117_9 ?_; refine checkKDirList_cons_tree ct_m10_15_117_10 ?_; rfl

def t_m10_15_120_0 : CertTree := (B 0x2e2825 39 (B 0x3a3734 54 (B 0x423c 24 (B 0x3d 42 (P 0x4f) (B 0 57 D (B 0 84 D (B 0 87 (B 0 102 (P 0x55) (P 0x46)) (P 0x64))))) (P 0x453d)) (B 0 81 (B 0x423c 24 (B 0x3d 42 (P 0x4f) (B 0 57 D (B 0 60 (B 0 84 D (B 0 87 (P 0x64) (B 0 96 (P 0x5b) (B 0 102 (P 0x4c) (P 0x46))))) (P 0x61)))) (P 0x453d)) (B 0 60 (P 0x706a423c) (B 0 24 (B 0xab4036 42 (P 0x4f48) (B 0 57 (P 0x664943) (B 0 84 (P 0x514943) (B 0 87 (P 0x736c) (B 0 96 (B 0 102 (B 0 105 (X 0 LeafCert.inExtraK0) (P 0x4b454342)) (P 0x46423f)) (P 0x6a63)))))) (B 0x3d36 42 (P 0xa5a348) (B 0 57 (P 0x614c) (B 0 105 (P 0x979161) (B 0x43423c 84 (P 0x4c) (P 0x5251))))))))) (B 0 96 (B 0x3a3734 57 (P 0x6c664f3d) (B 0 84 (P 0x72604f3d) (B 0 42 (P 0x664f48) (B 0x4f 105 (B 0xa55851 24 (B 0 102 (B 0 54 (P 0x4c42) (B 0 87 (P 0x6c645d) (P 0x5d554e))) (P 0x46423f)) (P 0x3d36)) (P 0x514b494342))))) (B 0 24 (B 0xab403127 87 (B 0x3a373634 105 (P 0xa39f524b) (P 0x4b494342)) (B 0 42 (B 0xb8b5b24839 54 (P 0x97945745423c) (B 0 81 (P 0x574f45423c) (P 0x37b4544f))) (B 0 54 (B 0 102 (B 0x46 105 (P 0x52514542bbb5b2ac433f) (P 0x696649433c36332d)) (P 0x544eb4ae463630)) (B 0 81 (B 0x4f 60 (P 0x8570696457) (P 0xb2aca0706a6461)) (B 0x4f 102 (B 0x3f 60 (P 0x4b43b4b2aeac9a695545) (P 0x52493cb2b1aea369645554)) (P 0xa2544e4845423f363330)))))) (B 0x3d3127 42 (B 0xb8b5b239 102 (P 0x635d544e4845423f) (B 0xb4453a 87 (P 0x48b1a59f5d4e) (P 0x6d5d4e49))) (B 0 102 (B 0x3630 57 (P 0x5e544e48423f3a33) (B 0 84 (P 0xa248a66d674c3a34) (P 0x6354423ab5aca9674c48))) (B 0x3a3630 87 (B 0xb5b44e4948453f 105 (P 0x423c37) (P 0x43423c)) (B 0x4e 84 (P 0x8d726d4c4934) (B 0xa64c 57 (P 0x675d58494834) (P 0x675d58525148)))))))))
theorem ct_m10_15_120_0 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 21 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_120_0 = true := by rfl
def t_m10_15_120_1 : CertTree := (B 0x3d3433 39 (B 0x4236302d 105 (P 0x4943403a37) (B 0x3c2e 54 (P 0x4f4845) (B 0 96 (P 0x4945403a37) (B 0xb14f 81 (P 0x4645) (P 0x48a35d54))))) (B 0 96 (B 0x4236302d 105 (P 0x494543403a37) (B 0x3c2e 102 (P 0x9f9c99665531) (P 0x57514e48453f31))) (B 0x36 105 (B 0xb140312e28 60 (B 0x4b 81 (B 0x615a573c2d 54 D (P 0x6964)) (P 0x46aca6a38e61)) (P 0x49bbaeaca5a25a4b)) (B 0x3c372e2d 87 (P 0x735845424030) (B 0x40 60 (P 0x57554e42b8a3705a4b) (B 0 57 (B 0xc05249 42 (P 0x48454239) (P 0x6c5e48)) (B 0x49 84 (P 0x856d676454) (B 0 42 (P 0x69665e454339) (B 0 102 (B 0xae91725d554c42 54 (B 0x4e 81 (X 0 LeafCert.inExtraK0) (P 0x45)) (P 0x584e)) (B 0x4c423a3130 54 (P 0x58574e) (B 0 81 (P 0x574f4645) (P 0x574f45))))))))))))
theorem ct_m10_15_120_1 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 24 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_120_1 = true := by rfl
def t_m10_15_120_2 : CertTree := (B 0x453d3c 60 (P 0xa088705a4c) (P 0x704f4c))
theorem ct_m10_15_120_2 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 39 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_120_2 = true := by rfl
def t_m10_15_120_3 : CertTree := (P 0x88856657483d3c)
theorem ct_m10_15_120_3 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 42 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) false t_m10_15_120_3 = true := by rfl
def t_m10_15_120_4 : CertTree := (B 0x453d3c 60 (P 0xa088705a4c) (P 0x704f4c))
theorem ct_m10_15_120_4 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 96 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_120_4 = true := by rfl
def t_m10_15_120_5 : CertTree := (B 0x3d3c343331 84 (B 0 60 (B 0x4e4845b2a95a554b 42 (P 0x57) (P 0x3a)) (P 0x4f49b1aea569645a55)) (P 0x605a4e4845b2a942))
theorem ct_m10_15_120_5 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 102 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_120_5 = true := by rfl
def t_m10_15_120_6 : CertTree := (B 0x3d3433312e 39 (B 0xa54b 42 (P 0x48) (P 0x52)) (B 0 96 (P 0x45) (B 0x36 102 (B 0x463a30 87 (P 0x5a514e493f) (B 0xac4e493f 57 D (P 0x70615d))) (B 0xb1463a30 54 (P 0xa09d5a543c) (B 0 81 (P 0x45) (B 0 84 (P 0x514c4b42) (B 0 42 (P 0x6d4f4b4839) (B 0 57 (P 0x675e5748) (B 0x48 60 (P 0x8e7069614b) (P 0x70615a4b))))))))))
theorem ct_m10_15_120_6 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 105 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_120_6 = true := by rfl
def t_m10_15_120_7 : CertTree := (B 0x22 21 (B 0x34312e2b2825 39 (B 0 54 (P 0x45423f3c3a) (B 0 57 (P 0x48423f3c3a) (B 0 81 (P 0x4845423f3c) (B 0 84 (B 0xa5663a37 60 (P 0x706c67) (P 0x726c)) (B 0 42 (P 0x8b6d67665e) (P 0x45aca9a6a067)))))) (B 0 42 (B 0 54 (P 0x45423f3c3a) (B 0 57 (P 0x48423f3c3a) (B 0 84 (B 0xa56d67663a37 24 (P 0x494640) (P 0x45b536)) (P 0x45aca9a66d6766)))) (B 0 96 (B 0xb1a04f 54 D (B 0 57 D (B 0 81 D (B 0 84 D (B 0 60 (B 0x727069 24 (P 0x453d36) (P 0x453d36)) (B 0 87 (P 0x6c6a63) (P 0x63))))))) (B 0x4f 54 (B 0x3a37 24 (P 0x5e5b524e4c494643403d) (B 0x3d27 57 (P 0x5e524e4c494643) (P 0x5e51))) (B 0 81 (B 0x37 84 (P 0x5e5b58524c4946433d3a) (B 0 57 (B 0x9c6d 87 (P 0xa6a59f9a6c66) (P 0x48a6a3967f6c66)) (B 0x48 60 (P 0x877260) (P 0x60)))) (B 0 84 (B 0x5e3a37 57 D (B 0xa56d6c6048 24 (P 0x4036) (P 0x27))) (B 0 57 (B 0x9c726d5e3a 87 (P 0x6c664e) (P 0xac966c66)) (P 0x45aca9a65e48)))))))) (B 0x3424 105 (B 0x3a312e2b28 24 (B 0x3db14027 54 (P 0x524f4c4946432d) (B 0 57 (P 0x5b55524c494643) (B 0 42 (P 0x6d663633) (B 0 96 (P 0xa5524b483633) (B 0x4f 84 (P 0x5b52514c494643) (P 0x5e5851)))))) (B 0x3d27 39 (B 0x3633 102 (P 0x4b4943423f) (B 0x46423f 87 (B 0xb14e 96 (P 0x4f) (P 0x45)) (P 0xa54e))) (B 0 42 (B 0x3633 102 (P 0x4b4943423f) (B 0x46423f 96 (P 0x4845) (P 0xa54f4b))) (B 0 96 (P 0x4b43b1a0524f3633) (B 0x4f 102 (P 0x4c4946433c363330) (B 0x43ac524946363330 84 D (B 0x57 57 D (P 0x51)))))))) (B 0x2e2d 96 (B 0x4b3c333027 54 (P 0x5d57514e45423f36) (B 0 57 (P 0x5d57514e48423f36) (B 0 60 (P 0x5b57514e4845423f36) (B 0 81 (P 0x5d57514e4845423f36) (B 0x61 24 (B 0x28 39 (P 0x484542403a31) (P 0x453daea9a870)) (P 0x5d514e4845423f3628)))))) (B 0x3c 102 (B 0x493a312b28 42 (B 0xa04f4b4233 24 (P 0x36) (B 0x3f 39 (B 0 54 D (B 0 87 (P 0x5d) (P 0x4e))) (P 0x45))) (B 0 39 (P 0x4f4b484233) (B 0xb54f 57 (P 0x9d9c6d37) (B 0 60 (P 0x46423f) (B 0 81 (P 0x4b37) (B 0xb14b 84 (P 0x48463d) (P 0x5e5848))))))) (B 0x33 24 (B 0xc031302b27 39 (P 0x5d4c4542403f3a36) (B 0x36 42 (P 0x6766635d4b45423f) (B 0x3a 54 (P 0x5b574e3d37) (B 0 87 (B 0xb1ab5855403f 57 (P 0x46) (P 0x4c49)) (P 0xa099856aab4e403f))))) (B 0x31302b2827 42 (P 0xaba3a093664b423f36) (B 0x3d 39 (P 0x5d4e4b4845423f36) (B 0x3a36 87 (P 0x494842403f) (B 0x553f 54 (P 0x85664e37) (P 0x9d5d584e))))))))))
theorem ct_m10_15_120_7 : checkOneKTree (-10) (125) 15 120 0x1200241009200001240048001208000 0x1000000000000000000000000008000 0x190c325860a4c908960000000 117 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) true t_m10_15_120_7 = true := by rfl
def hp1Cert_m10_15_120 : List CertTree := [t_m10_15_120_0,t_m10_15_120_1,t_m10_15_120_2,t_m10_15_120_3,t_m10_15_120_4,t_m10_15_120_5,t_m10_15_120_6,t_m10_15_120_7]

theorem checkHp1_m10_15_120 : checkKAll (-10) (125) 15 120 (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 120)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (-10))))) (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) hp1Cert_m10_15_120 = true := by
  have hPc : (Nat.land 0x1200241009200001240048001208000 (rangeMask 15 120)) = 0x1200241009200001240048001208000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000000008000 := by rfl
  have hRem : (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (-10))))) = 0x190c325860a4c908960000000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m10_15_120
  refine checkKAll_of_dirs (cs1 := [t_m10_15_120_4,t_m10_15_120_5,t_m10_15_120_6,t_m10_15_120_7]) (aBits := [21,24,39,42,54,57,60]) (bBits := [81,84,87,96,102,105,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m10_15_120_0 ?_; refine checkKDirList_cons_tree ct_m10_15_120_1 ?_; refine checkKDirList_cons_tree ct_m10_15_120_2 ?_; refine checkKDirList_cons_tree ct_m10_15_120_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m10_15_120_4 ?_; refine checkKDirList_cons_tree ct_m10_15_120_5 ?_; refine checkKDirList_cons_tree ct_m10_15_120_6 ?_; refine checkKDirList_cons_tree ct_m10_15_120_7 ?_; rfl

def hp0Cert_m10_15 : List (List CertTree) := [hp1Cert_m10_15_39,hp1Cert_m10_15_42,hp1Cert_m10_15_54,hp1Cert_m10_15_57,hp1Cert_m10_15_60,hp1Cert_m10_15_81,hp1Cert_m10_15_84,hp1Cert_m10_15_87,hp1Cert_m10_15_96,hp1Cert_m10_15_102,hp1Cert_m10_15_105,hp1Cert_m10_15_117,hp1Cert_m10_15_120]

theorem checkHp0_m10_15 : checkHp0Cert (-10) 0x1200241009200001240048001208000 15 (inExtraK0 (-10)) (inExtra (-10)) (inLoss (-10)) [21,24,39,42,54,57,60,81,84,87,96,102,105,117,120] hp0Cert_m10_15 = true := by
  unfold hp0Cert_m10_15
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m10_15_120 ?_
  rfl

end Gk04
