import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m30_74_84 : List CertTree :=
[(B 0x64636261605e5d595857565453524e484645444342413f3c 80 (P 0x34) (K 0x3736)),(P 0x5a4b),(B 0x646361605e5d5c595857565453524e4846454342413f3c3a39 80 (P 0x34) (P 0x36))]

theorem checkHp1_m30_74_84 : checkKAll (-30) (128) 74 84 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 84)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 84)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 84)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_84 = true := by rfl

def hp1Cert_m30_74_87 : List CertTree :=
[(B 0x695f5043 77 (P 0x66) D),(B 0x695f5043 77 (P 0x66) D),(B 0x7e6f68666362605d595857545352513f3c 81 (B 0x944d48454439 80 (P 0x49) (P 0x42)) (B 0x948d4d48454441 80 (P 0x43) (P 0x42)))]

theorem checkHp1_m30_74_87 : checkKAll (-30) (131) 74 87 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 87)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 87)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 87)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_87 = true := by rfl

def hp1Cert_m30_74_95 : List CertTree :=
[(B 0x664e4d3c 84 (P 0x85827a69817f7e766860595857) D),(B 0x5a554640 81 (P 0x5750) (P 0x6d696863615850)),(B 0x5e575548 84 (P 0x5f) D),(P 0x685f5e5d5c58555442),(B 0x5e 84 (P 0x5f) D)]

theorem checkHp1_m30_74_95 : checkKAll (-30) (139) 74 95 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 95)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 95)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 95)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_95 = true := by rfl

def hp1Cert_m30_74_96 : List CertTree :=
[(P 0x8d87847e787572696865605d5a5754524e4b4a3f3c393633),(B 0 84 (P 0x665e) D),(P 0x68504f4e4c4b4948),(B 0x695c5a443b39 84 (P 0x5e) D),(B 0x66 84 (P 0x5f5e) D)]

theorem checkHp1_m30_74_96 : checkKAll (-30) (140) 74 96 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 96)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 96)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 96)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_96 = true := by rfl

def hp1Cert_m30_74_102 : List CertTree :=
[(B 0x4e34 96 (P 0x6865635a5754525139) (B 0x513c 87 (P 0x6463625a575654523f) (B 0x635452 84 (P 0x66655a585742) (B 0x817e69685857 80 (P 0x4f4c36) (P 0x5f5a4f463d))))),(B 0x4e3c 87 (P 0x978b756362605a544542403f) (B 0x855a524740 84 (P 0x64625850) (B 0x64625f58 95 D (B 0 81 (K 0x55) (K 0x55))))),(B 0x65615f5c56504e3e3c38 80 D (B 0 84 (P 0x58) (B 0 87 D (K 0)))),(B 0x68594e44423c3b 87 (P 0x3d) (P 0x6256)),(B 0x4e3c38 80 (P 0x4540) (B 0x5a5046 84 (P 0x76686564625f5c5958574c4241) (B 0x6864635e5c58534f4942413a 87 D (K 0)))),(B 0x524e3c 84 (B 0x9a7c746866594642403b 81 (P 0x5a) (P 0x5a4441)) (B 0x65756660423a 87 (P 0x44403f) (B 0x5a5853494740 81 D (B 0 95 (K 0x55) (K 0x55)))))]

theorem checkHp1_m30_74_102 : checkKAll (-30) (146) 74 102 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 102)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 102)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 102)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_102 = true := by rfl

def hp1Cert_m30_74_107 : List CertTree :=
[(B 0x4e42 84 (P 0x59533b) D),(B 0x4e4d37 84 (P 0x85817f77746867666559575038) D),(B 0 84 (P 0x5953) (B 0 87 (P 0x5f5e) (B 0 96 (B 0x65605f 81 D (B 0 80 (B 0x4f 95 D (K 0)) (B 0x4f 95 (K 0x55) (K 0x55)))) (B 0x7a5f 80 (B 0x8554 95 D (B 0 81 (K 0x50) (K 0x50))) (B 0x544f 81 (B 0x50 95 (K 0x55) (K 0x55)) (B 0x50 95 (K 0x55) (K 0x55)))))))]

theorem checkHp1_m30_74_107 : checkKAll (-30) (151) 74 107 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 107)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 107)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 107)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_107 = true := by rfl

def hp1Cert_m30_74_110 : List CertTree :=
[(B 0x5752514f4c3432 81 (P 0x694d) (P 0x644d)),(B 0x855f5e574d4645 95 D (B 0 96 D (B 0 77 D (B 0 84 (P 0x50) (B 0 102 (B 0x4e 87 D (K 0)) D))))),(B 0x6864594e4d4645 96 (P 0x48) (P 0x5250)),(B 0x524f 84 (P 0x50) (B 0x60 87 D (B 0 95 D (B 0 77 D (B 0 96 (K 0x54) (K 0x54)))))),(B 0x41403a32 84 (P 0x6058524f4c48) (B 0x686766 102 (B 0x524f4e4c36 87 D (B 0 95 D (B 0 81 (B 0x4d 96 D (K 0)) (B 0x4d 96 (K 0x54) (K 0x54))))) D))]

theorem checkHp1_m30_74_110 : checkKAll (-30) (154) 74 110 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 110)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 110)) (peelOutside (154) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 110)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_110 = true := by rfl

def hp1Cert_m30_74_116 : List CertTree :=
[(B 0x585149483c3b 80 (P 0x4f4c) (B 0x5d4640 110 (P 0x615752) (P 0x67574c3d))),(P 0x5e7e5d524e),(B 0 84 (P 0x504e41) (P 0x777568)),(P 0x56534e494746),(B 0x4947 84 (P 0x41) (P 0x58)),(P 0x5e7e5d524e)]

theorem checkHp1_m30_74_116 : checkKAll (-30) (160) 74 116 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 116)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 116)) (peelOutside (160) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 116)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_116 = true := by rfl

def hp1Cert_m30_74_117 : List CertTree :=
[(P 0x6f686663605d5a57544b48453f3c),(B 0x635d514b4945403f 84 (P 0x64766859) (P 0x685e)),(P 0x5d55514d),(P 0x59555150),(P 0x504d),(P 0x504d),(P 0x81807f636260514b49),(P 0x665e5550),(P 0x53514d),(B 0x7e5d5147 80 (P 0x634b) (P 0x64604b))]

theorem checkHp1_m30_74_117 : checkKAll (-30) (161) 74 117 (Nat.land 0x304841809324021808900900000000 (rangeMask 74 117)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 117)) (peelOutside (161) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 117)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_74_117 = true := by rfl

def hp0Cert_m30_74 : List (List CertTree) := [hp1Cert_m30_74_84,hp1Cert_m30_74_87,hp1Cert_m30_74_95,hp1Cert_m30_74_96,hp1Cert_m30_74_102,hp1Cert_m30_74_107,hp1Cert_m30_74_110,hp1Cert_m30_74_116,hp1Cert_m30_74_117]

theorem checkHp0_m30_74 : checkHp0Cert (-30) 0x304841809324021808900900000000 74 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [77,80,81,84,87,95,96,102,107,110,116,117] hp0Cert_m30_74 = true := by
  unfold hp0Cert_m30_74
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_74_117 ?_
  rfl

def hp0Cert_m30_77 : List (List CertTree) :=
[[(P 0x624645433e37),(P 0x624645433e37)],[(P 0x39),(P 0x53524e46)],[(B 0x979482665f5a574d4a3a 81 (P 0x3e38) (P 0x7664626160585554504f43)),(P 0x5a5552514b4a3d3a),(P 0x817669686564605c58575552514f4d4846)],[(B 0x945a574a39 81 (P 0x37) (P 0x5f54525143)),(P 0x42413e39),(P 0x41403f),(B 0x4d4a39 84 (P 0x3b3a) D)],[(B 0x573f36 81 (P 0x4d3e3735) (B 0x4b 96 (P 0x87857e757269655d5a5452514e423d3a39) (B 0x627f78706d6965615f5a54524f4037 84 (P 0x48) (B 0x50 95 D (B 0x3a 87 D (K 0)))))),(P 0x65605f5e5a58575352515048464544413f),(P 0x5e5d5a58575453524e4c423f),(B 0x5d5a585755535251504f4e4d4c484645413f 87 D (K 0)),(P 0x5f5d5a5857544b)],[(B 0x514d4846 84 D (P 0x62817f67665244)),(P 0x605c595755514d494846)],[(B 0x5751 81 (P 0x50) (B 0 84 (P 0x53) (B 0 102 (P 0x5a) D))),(P 0x83746867665f5c5653504f4847403e3d3a),(P 0x574e4d4c4847403d),(P 0x4a49484740),(B 0x4841403e3d 87 (P 0x3b) (B 0x5c554947 84 (P 0x6f677468665738) (P 0x64574d38)))],[(B 0x636057554e4b48464542403f 96 (P 0x524f) (P 0x5f4f)),(P 0x605f5e5957534c4b4948),(P 0x605a5554514e),(P 0x585554),(P 0x62605d5a5857564e4b),(P 0x4d4c4b4948)]]

theorem checkHp0_m30_77 : checkHp0Cert (-30) 0x304841809324021808900900000000 77 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [80,81,84,87,95,96,102,107,110,116,117] hp0Cert_m30_77 = true := by rfl

def hp0Cert_m30_80 : List (List CertTree) :=
[[(P 0x56464538)],[(B 0x65 84 (P 0x66) D),(P 0x46)],[(P 0x638f805f5a574b3d3a),(P 0x48464342413d3a)],[(P 0x564745413e3c3938),(B 0x60 81 D (P 0x62)),(P 0x6463618d858172665f5a5452504d4845403c3938)],[(B 0x655e5d5638 84 (P 0x58) (B 0 87 D (B 0 95 D (B 0 96 D (K 0))))),(P 0x5c8481807e7a766766656274685d59584e4b423f),(P 0x514f4e4c4b4442403f),(P 0x504f4e4c4b4542403f),(B 0x605e5d 87 D (B 0 95 D (K 0)))],[(B 0 84 (P 0x595853) (B 0x58 102 (B 0x5554 87 D (B 0x56 95 D (B 0 96 D (K 0)))) D)),(B 0x756f676659504f4b47 87 (P 0x44) (P 0x787774736968)),(B 0x5581625d544e4b47 87 (P 0x5c) (B 0 95 (P 0x5f) (B 0x69 96 (K 0x5a) (K 0x5a))))],[(B 0x54524f 95 D (P 0x64)),(B 0x4b403e 96 (P 0x48) (B 0x675c508d666052 102 (P 0x4642) (B 0x565342 87 D (B 0x7368 95 (P 0x43) (B 0 107 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)))))),(B 0x71684b474640 95 (P 0x5c5a524f4c43) (P 0x5d5a5352514c)),(P 0x4a4746),(B 0x857c67665a5655544b4746403e 102 (P 0x42) D)],[(P 0x6351504e4d),(P 0x5351),(P 0x7a6964626153514f4e4b),(P 0x665f),(P 0x6356514e4d)]]

theorem checkHp0_m30_80 : checkHp0Cert (-30) 0x304841809324021808900900000000 80 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [81,84,87,95,96,102,107,110,116,117] hp0Cert_m30_80 = true := by rfl

def hp0Cert_m30_81 : List (List CertTree) :=
[[],[],[(B 0x67614b4948464443413e3b 87 (P 0x6462) (P 0x6462))],[(B 0x504f936f66635554524d4b48453c39 84 (P 0x3a) D)],[(B 0x5f5d 87 D (K 0))],[(B 0x59574f3d 95 (P 0x618e675e5c51504341) (B 0x5e58514341 87 (P 0x3e) (P 0x623b))),(B 0x5a583f3e3d 87 D (B 0x56 96 D (B 0 95 (K 0x5c) (K 0x5c))))],[(B 0x7a6959585752504f4d444341 96 (P 0x5f) (B 0x675f 87 (P 0x56) (P 0x53))),(B 0x524d474341 84 (P 0x635958565340) (B 0x7a7169686558565350 102 D D)),(B 0x5f5d56 84 (P 0x58) (B 0 95 D (B 0 96 D (K 0)))),(B 0x825857504f4d44434140 102 (B 0x6155 87 D (B 0 95 D (B 0 96 D (K 0)))) D)],[(B 0x4643 96 (P 0x585582757466) (B 0x5f 107 (P 0x615c5850) (B 0x50 87 (P 0x625c56) (B 0x82685c4d47 95 (P 0x64625a) (P 0x73644f))))),(P 0x5f5c53),(P 0x5f5c5552504f4b),(P 0x615f5a55504f),(P 0x655e58504f494743),(P 0x5853)],[(P 0x66),(P 0x636054514e)]]

theorem checkHp0_m30_81 : checkHp0Cert (-30) 0x304841809324021808900900000000 81 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [84,87,95,96,102,107,110,116,117] hp0Cert_m30_81 = true := by rfl

def hp0Cert_m30_84 : List (List CertTree) :=
[[(P 0x4e4d4c474642413e3d)],[(P 0x5755534f4e4d4c46454442),(P 0x766463605f5d5a595854504e)],[(P 0x8382777574726f6867595653504f444140),(B 0x655d5a59555453504f4947 95 (P 0x51) (B 0x645e 96 (P 0x4c) (K 0)))],[(P 0x575653504f4d443e),(P 0x5a5951),(P 0x5e5c595448),(P 0x544e4d),(P 0x403e)],[(P 0x625f5653),(P 0x66645e5c555352504f4d4c),(P 0x4a47),(B 0x68675c56555047 102 (P 0x54534a) (P 0x615d585346)),(B 0x6840 102 (P 0x4a) (B 0x60585546 96 (P 0x4c) (B 0x697664615244 95 D (P 0x5c534d))))],[(P 0x5c595453),(P 0x58),(P 0x5d595453)]]

theorem checkHp0_m30_84 : checkHp0Cert (-30) 0x304841809324021808900900000000 84 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [87,95,96,102,107,110,116,117] hp0Cert_m30_84 = true := by rfl

def hp0Cert_m30_87 : List (List CertTree) :=
[[],[(P 0x625f5e58565554534e)],[(B 0x65504c4b4947 95 D D),(P 0x4e4d49),(B 0x585644 102 D D)],[(P 0x5c5a52),(P 0x635f5c5655524f4d4c4746),(P 0x6261604a),(P 0x615f5655524f4d4c4746),(B 0x7c685352 95 D (P 0x5e))]]

theorem checkHp0_m30_87 : checkHp0Cert (-30) 0x304841809324021808900900000000 87 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [95,96,102,107,110,116,117] hp0Cert_m30_87 = true := by rfl

def hp0Cert_m30_95 : List (List CertTree) :=
[[(K 0x654b4947)],[(B 0 102 (K 0x6563) D),(K 0x69)],[(P 0x4e)],[(P 0x7469666151504f),(P 0x5d5c5a)],[]]

theorem checkHp0_m30_95 : checkHp0Cert (-30) 0x304841809324021808900900000000 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [96,102,107,110,116,117] hp0Cert_m30_95 = true := by rfl

def hp0Cert_m30_96 : List (List CertTree) :=
[[],[(K 0x694a)],[(K 0x5a4e),(B 0x7a776361605f5c534f49 102 (K 0x62) D)],[(P 0x5452504d),(P 0x5851)]]

theorem checkHp0_m30_96 : checkHp0Cert (-30) 0x304841809324021808900900000000 96 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [102,107,110,116,117] hp0Cert_m30_96 = true := by rfl

def hp0Cert_m30_102 : List (List CertTree) :=
[[],[(K 0)],[(P 0x5e54)]]

theorem checkHp0_m30_102 : checkHp0Cert (-30) 0x304841809324021808900900000000 102 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [107,110,116,117] hp0Cert_m30_102 = true := by rfl

def hp0Cert_m30_107 : List (List CertTree) :=
[]

theorem checkHp0_m30_107 : checkHp0Cert (-30) 0x304841809324021808900900000000 107 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [110,116,117] hp0Cert_m30_107 = true := by rfl

def hp0Cert_m30_110 : List (List CertTree) :=
[]

theorem checkHp0_m30_110 : checkHp0Cert (-30) 0x304841809324021808900900000000 110 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [116,117] hp0Cert_m30_110 = true := by rfl

def hp0Cert_m30_116 : List (List CertTree) :=
[]

theorem checkHp0_m30_116 : checkHp0Cert (-30) 0x304841809324021808900900000000 116 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [117] hp0Cert_m30_116 = true := by rfl

def hp0Cert_m30_117 : List (List CertTree) :=
[]

theorem checkHp0_m30_117 : checkHp0Cert (-30) 0x304841809324021808900900000000 117 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [] hp0Cert_m30_117 = true := by rfl

def hp1Cert_m28_30_42 : List CertTree :=
[]

theorem checkHp1_m28_30_42 : checkKAll (-28) (44) 30 42 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 42)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_42 = true := by rfl

def hp1Cert_m28_30_54 : List CertTree :=
[(P 0x57)]

theorem checkHp1_m28_30_54 : checkKAll (-28) (56) 30 54 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 54)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_54 = true := by rfl

def hp1Cert_m28_30_57 : List CertTree :=
[(P 0x57554f),(P 0x675b5a585554)]

theorem checkHp1_m28_30_57 : checkKAll (-28) (59) 30 57 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 57)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_57 = true := by rfl

def hp1Cert_m28_30_60 : List CertTree :=
[(P 0x615a5857524f4c),(P 0x64605e5a5857524f),(P 0x6a66645e58524f4c49),(P 0x69645857524f4c)]

theorem checkHp1_m28_30_60 : checkKAll (-28) (62) 30 60 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 60)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_60 = true := by rfl

def hp1Cert_m28_30_72 : List CertTree :=
[(P 0x615e5b584c),(P 0x5e5b58),(P 0x58),(P 0x5e58)]

theorem checkHp1_m28_30_72 : checkKAll (-28) (74) 30 72 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 72)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_72 = true := by rfl

def hp1Cert_m28_30_87 : List CertTree :=
[(B 0x615e5b4f4c494845 42 (P 0x3f) (P 0x6a64)),(P 0x5e5b554f4c494845),(P 0x4f)]

theorem checkHp1_m28_30_87 : checkKAll (-28) (89) 30 87 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 87)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_87 = true := by rfl

def hp1Cert_m28_30_99 : List CertTree :=
[(B 0x615e55524f4c49403a34312e2d2b2a25 60 (B 0 72 (P 0x3f) (B 0x9a63585742 42 D (B 0 54 (P 0x33) (B 0 57 D (B 0 87 (P 0x27) (X 0 LeafCert.inExtraK0)))))) (P 0x5739)),(B 0x5e5b554f4c49403f3d3a3731302e2b2a 60 (P 0x4e) (P 0x60584e39)),(P 0x5e584f4c4b4943403d3c3a),(P 0x5b4f4c4846403f3d3a),(P 0x766a69665a574f4c4b4948403d3a),(P 0x5b4f4c4846403f3d3a),(B 0x5e5b554f4c493f3d3a3731302e2b2a 54 (P 0x48) (P 0x33))]

theorem checkHp1_m28_30_99 : checkKAll (-28) (101) 30 99 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 99)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_99 = true := by rfl

def hp1Cert_m28_30_102 : List CertTree :=
[(P 0x615e5b55524f4c4645403a3936342e),(P 0x5e5b58554f4c484645403a393634),(P 0x4f4c464540),(P 0x4c4645),(P 0x4c4645),(P 0x4c494645),(P 0x5e4f4c494846403d3a39)]

theorem checkHp1_m28_30_102 : checkKAll (-28) (104) 30 102 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 102)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_102 = true := by rfl

def hp1Cert_m28_30_105 : List CertTree :=
[(P 0x58524f4c494643403a3934),(B 0x48423f3c3a39363433 54 (P 0x66615a4b) (P 0x4c46403d)),(P 0x58524f4342403f3d3a3734),(P 0x5a554e4542),(P 0x66605752514342403f3a),(P 0x87817e5e5b4c3f3a37343130),(B 0x2b2a25 39 (P 0x645e58524f4c494643403a39312e2d) (B 0x3a3024 60 (P 0x4948a59f9d96939087695752) (P 0x6a5b584c49a59f969390877866524839))),(B 0x4c494643403a37342b2a28251f 54 (P 0x69675e5b5887817566) (B 0 39 (P 0x5e5b584f9d6152) (B 0x52 42 (P 0x695b87645855) (B 0x58 99 (B 0x5e4f332421 60 (P 0x39) (P 0x604839)) (P 0x695e4f2421)))))]

theorem checkHp1_m28_30_105 : checkKAll (-28) (107) 30 105 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 105)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_105 = true := by rfl

def hp1Cert_m28_30_120 : List CertTree :=
[(B 0x43403d3a3734312e2b251c1610 42 (P 0x5e5b5855524f4c49461e) (B 0x12 105 (B 0x2a15 54 (P 0x4f4b493c30) (P 0x6661)) (B 0x49 54 (B 0x75662a1e 102 (P 0x5a58524c2118) (B 0x4c 60 (P 0x85675a5239) (P 0xb2695b58524f39))) (B 0x522a1e 57 (P 0x7f615a855b584f4c) (B 0 102 (B 0x5a4c3f362118 60 (P 0x4239) (P 0x5839)) (B 0x4c2d21 72 (P 0x82756a4236) (B 0x756a 87 (P 0x3f33) (B 0x63 99 (B 0x4f1b 60 (P 0x4224) (X 0x24 LeafCert.inExtraK0)) (P 0x574f391b))))))))),(B 0x403a3734312e2b28251c16 99 (P 0x6a6964615e5b5855524f4c494643) (B 0x1b 87 (P 0x69605e5b5855524f4c49464327) (B 0x3927 105 (P 0x4c49464315) (B 0x49 57 (B 0x91554f2d21 54 (P 0x5b4c1e) (P 0x3f2a1e)) (B 0x3f2d21 102 (B 0x463618 60 (P 0x6a664830) (B 0 54 (P 0x5a58524c2a) (P 0xa65a582a))) (B 0x46 54 (B 0x4c2a 60 (B 0x7e605a5248 72 (K 0) (P 0x30)) (P 0x524824)) (B 0x4c2a1e 60 (P 0x64605a5852) (P 0x605e5824)))))))),(B 0x614c49403a3934312e2b2a2825 60 (P 0x5eb28784665a48) (P 0x5a524824)),(B 0x975b5a584f4c4943403a3734312e2d2b2a2825 60 (P 0x30) (P 0x51)),(B 0x6052514c4943403a393734312e2d2b2a2825 72 (P 0x3630) (B 0x4230 87 D (X 0 LeafCert.inExtraK0))),(P 0x4036343331),(P 0x493a393734),(B 0x5e4f4c4943403a3734312e2b28251c 54 (B 0x66522a1e 57 D (B 0x3c2d21 60 (P 0x24) (B 0 72 D (B 0 87 (P 0x27) (X 0 LeafCert.inExtraK0))))) (P 0x612a1e)),(B 0x4c494643403a37342e2b2825 57 (P 0x58524f3f36) (B 0x3f362d 54 (B 0x61522a 60 (P 0x48) (P 0x30)) (P 0x5a2a))),(B 0x43403a3734312b 54 (P 0x3c) (B 0x61 60 (P 0x605142) (P 0x58525142)))]

theorem checkHp1_m28_30_120 : checkKAll (-28) (122) 30 120 (Nat.land 0x1000248008001001240048040000000 (rangeMask 30 120)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 120)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_30_120 = true := by rfl

def hp0Cert_m28_30 : List (List CertTree) := [hp1Cert_m28_30_42,hp1Cert_m28_30_54,hp1Cert_m28_30_57,hp1Cert_m28_30_60,hp1Cert_m28_30_72,hp1Cert_m28_30_87,hp1Cert_m28_30_99,hp1Cert_m28_30_102,hp1Cert_m28_30_105,hp1Cert_m28_30_120]

theorem checkHp0_m28_30 : checkHp0Cert (-28) 0x1000248008001001240048040000000 30 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [39,42,54,57,60,72,87,99,102,105,120] hp0Cert_m28_30 = true := by
  unfold hp0Cert_m28_30
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_30_120 ?_
  rfl

def hp1Cert_m28_39_42 : List CertTree :=
[]

theorem checkHp1_m28_39_42 : checkKAll (-28) (53) 39 42 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 42)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_42 = true := by rfl

def hp1Cert_m28_39_54 : List CertTree :=
[]

theorem checkHp1_m28_39_54 : checkKAll (-28) (65) 39 54 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 54)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_54 = true := by rfl

def hp1Cert_m28_39_57 : List CertTree :=
[(P 0x5b5a575554524e49)]

theorem checkHp1_m28_39_57 : checkKAll (-28) (68) 39 57 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 57)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_57 = true := by rfl

def hp1Cert_m28_39_60 : List CertTree :=
[(P 0x667e726a5b5a575552),(B 0x6661605a52 42 D (P 0x5b5855)),(P 0x756a69635b575552)]

theorem checkHp1_m28_39_60 : checkKAll (-28) (71) 39 60 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 60)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_60 = true := by rfl

def hp1Cert_m28_39_72 : List CertTree :=
[(B 0x6f6a69646155524f4b4946433d3a37 60 (P 0x3f) (P 0x574e)),(P 0x6764615755524f484643)]

theorem checkHp1_m28_39_72 : checkKAll (-28) (83) 39 72 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 72)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_72 = true := by rfl

def hp1Cert_m28_39_87 : List CertTree :=
[(B 0x43403d3c3a37342e28 60 (P 0x666357545245423f39) (B 0x4e94918b6957523f 54 (P 0x6a61) (P 0x7b6661))),(B 0x615855524b4643403d3c3a3734 57 (P 0x4536) (P 0x545145)),(P 0x615a58555249),(P 0x5552),(B 0x615855524b4643403d3c3a3734 57 (P 0x4536) (P 0x545145))]

theorem checkHp1_m28_39_87 : checkKAll (-28) (98) 39 87 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 87)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_87 = true := by rfl

def hp1Cert_m28_39_99 : List CertTree :=
[(B 0x524c4b49433d3c3a3937 87 (P 0x4e3f) (B 0x55 57 (P 0x4e) (B 0x5b45 72 (B 0x4e 54 D (B 0 60 D (X 0 LeafCert.inExtraK0))) (P 0x644e)))),(B 0x6152433c3a3734 60 (P 0x5a58574b4839) (B 0x554b4948 57 (P 0x4e36) (B 0x605136 72 (P 0x3f) (X 0 LeafCert.inExtraK0)))),(P 0x6d6a64615e5b5a58554c494846433a3734332e),(P 0x6966615e5b5857524c48433a39373433),(P 0x3c3a3937),(B 0x64615e5855524f4c4943403a37342e2b28 54 (P 0x2a) (P 0x3ca367))]

theorem checkHp1_m28_39_99 : checkKAll (-28) (110) 39 99 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 99)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_99 = true := by rfl

def hp1Cert_m28_39_102 : List CertTree :=
[(B 0x916155524c4946433d3736343331 60 (P 0x42) (P 0x675b5851)),(B 0x615a4b433f3c3734 60 (P 0x4e49463d) (B 0x524e 57 (B 0 42 (B 0 72 (X 0x49 (LeafCert.neitherK0 [(81,[(-55,-1),(-40,1),(-36,-1),(-22,-1)]),(66,[(-67,-1),(-40,1),(-37,-2)]),(47,[(-55,1),(-37,-1)]),(32,[(-67,1),(-55,1)]),(17,[(-67,-1)]),(21,[(-36,1)])])) (K 0x5191646046)) (P 0x453a36)) (B 0x55 42 (P 0x3a36) (B 0 72 (P 0x494542) (P 0x5854514642))))),(B 0x5b3f9a5a4f43 54 (P 0x615552463a37) (P 0x61555249463a37)),(B 0x6657433f 42 (P 0x554c4948) (P 0x5a4e4b945545)),(B 0x6a524b4643 42 (B 0x4e4c 54 (P 0x63605854) (P 0x64605551)) (P 0x6463544e4c45)),(B 0x615a4b433f3c3734 60 (P 0x3d39) (B 0x524e 72 (B 0x46 57 (B 0x519455 42 (X 0x45 (LeafCert.neitherK0 [(21,[(-63,-1),(-48,1)])])) (P 0x3a36)) (B 0 42 (P 0x453a36) (P 0x54514945))) (B 0x46 57 (P 0x9463545149) (P 0x58555451)))),(B 0xa35b5855524f4c4946433937363431 57 D (P 0x6445))]

theorem checkHp1_m28_39_102 : checkKAll (-28) (113) 39 102 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 102)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_102 = true := by rfl

def hp1Cert_m28_39_105 : List CertTree :=
[(B 0x4031302e2d2a 60 (P 0x4f94918b8878693f3d3c3633) (B 0x3d 99 (P 0x6966615e574f4c483936) (B 0x5b4c494645433634332b 54 (P 0x4b3c) (P 0x645554523c)))),(B 0x61 60 (B 0x6657483a 42 (P 0x5e58554b4946433d) (B 0x3d 57 (P 0x5a4c4b3f3c) (P 0x7e675e5a55524f4c))) (B 0x9a84665a574b493d3a 42 (P 0x5b58514542) D)),(B 0x938466574b483c 42 (P 0x4946) (B 0x69423d 57 (P 0x5146) (P 0x875e513f))),(B 0x3a3934 60 (B 0x665748 54 (P 0x524f4b49433d) (B 0x9491524b433c 72 (P 0x5b4f) (P 0x5b4f))) (P 0x7869665748)),(B 0x31302e2d2a 99 (P 0x4f4c494846454342393634332b) (B 0xa336 54 (B 0x614c34 57 (P 0x8d67544b423f3c) (B 0x9a979493675445 60 (P 0x3a) (P 0x524b3d))) (P 0x6454979491887c615b4c4b433c34)))]

theorem checkHp1_m28_39_105 : checkKAll (-28) (116) 39 105 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 105)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_105 = true := by rfl

def t_m28_39_120_0 : CertTree := (B 0x9c403d36342e272524211f1c1b 54 (P 0x5593908b8a5a3733) (B 0 105 (B 0x9a93524b3733 72 (P 0x42) (B 0 57 (B 0 87 (P 0x42) (B 0x4e 60 (P 0x51) (B 0 99 (P 0x45) (B 0 102 (K 0) (P 0x3f))))) (P 0x6760))) (B 0x5243 99 (B 0x9f4c4b453c33 60 (B 0 87 D (P 0x5851)) (P 0x5e57)) (B 0x9f555445 60 (P 0x635e575142) (P 0x675851)))))
theorem ct_m28_39_120_0 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 42 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_39_120_0 = true := by rfl
def t_m28_39_120_1 : CertTree := (B 0x3d2e2d251f 57 (B 0x4b30 60 (P 0x8e84615b4f4c3a) (B 0x885b3c3a 99 (P 0x4839342b) (P 0x66616058))) (B 0 102 (B 0x9a9375665b5549463a37342821 99 (P 0x3633) (B 0x33 60 D (P 0x675224))) (B 0x21 72 (B 0x4e3c 87 (P 0x61605a544b463730) (P 0x5251453f3730)) (B 0 87 (B 0x43a29c948463615b55544e3c3730 99 (P 0x45) (P 0x33)) (B 0x3730 60 (B 0x5a 99 (P 0x9a938b67615e5857524f4824) (P 0x5852514f4b483a39342b)) (B 0x5a3a 99 (P 0x67605e5857524b4839342b) (P 0x9a9493858467666160584b4924)))))))
theorem ct_m28_39_120_1 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 54 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_39_120_1 = true := by rfl
def t_m28_39_120_2 : CertTree := (B 0xa95b5a3a3734b13d2e28 60 D (B 0 54 (P 0x886a61555246433c) (P 0x886a61554946433c33)))
theorem ct_m28_39_120_2 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 57 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_39_120_2 = true := by rfl
def t_m28_39_120_3 : CertTree := (B 0x8d4c3734b19c695e574f483d392e2b 54 (P 0x4b433c332d) (P 0x61584333))
theorem ct_m28_39_120_3 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 60 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_39_120_3 = true := by rfl
def t_m28_39_120_4 : CertTree := (B 0x3d3c3a34 54 (B 0x5b433733 60 (P 0x60) (P 0x60)) (P 0x4e4b423f33))
theorem ct_m28_39_120_4 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 72 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_39_120_4 = true := by rfl
def t_m28_39_120_5 : CertTree := (B 0x3d3c3a34 54 (P 0x51433733) (P 0x4e4b423f33))
theorem ct_m28_39_120_5 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 87 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_39_120_5 = true := by rfl
def t_m28_39_120_6 : CertTree := (B 0x493734b18a695e574f483a392e2b 54 (P 0x4b433c332d) (P 0x61584333))
theorem ct_m28_39_120_6 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 99 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_39_120_6 = true := by rfl
def t_m28_39_120_7 : CertTree := (B 0xa95b5a3a34b13d372e28 54 (P 0xa361555246433c) (P 0xa36155524946433c))
theorem ct_m28_39_120_7 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 102 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_39_120_7 = true := by rfl
def t_m28_39_120_8 : CertTree := (B 0x3d342e251f 57 (B 0x9a5a4b302d 102 (B 0x949388855b 60 (P 0x57523a) (B 0 99 (P 0x48392b) (P 0x605852))) (P 0x453f3628)) (B 0 102 (B 0xa99a9375665b5549463a372821 60 D (P 0x6a)) (B 0x21 72 (B 0x4e3c2d 87 (P 0x61605a54514b4630) (B 0x8463615b5554513a3730 60 (P 0x5a) (P 0x42))) (B 0 87 (B 0x645b544e3c37302d 60 (P 0x666155514f3a) (P 0x8481756a633a)) (B 0x3730 60 (B 0x5a 99 (P 0x8b857e696661605e57524f4824) (P 0x676052514f4b483a392b)) (B 0x5a3a 99 (X 0x7e6f6961605e52514b48392b LeafCert.inExtraK0) (P 0x43a9a39a9484666160514b4924)))))))
theorem ct_m28_39_120_8 : checkOneKTree (-28) (131) 39 120 0x1000248008001001240048000000000 0x1000000000000000000008000000000 0x304a0180c325860a4c900964224000 105 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_39_120_8 = true := by rfl
def hp1Cert_m28_39_120 : List CertTree := [t_m28_39_120_0,t_m28_39_120_1,t_m28_39_120_2,t_m28_39_120_3,t_m28_39_120_4,t_m28_39_120_5,t_m28_39_120_6,t_m28_39_120_7,t_m28_39_120_8]

theorem checkHp1_m28_39_120 : checkKAll (-28) (131) 39 120 (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 120)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_39_120 = true := by
  have hPc : (Nat.land 0x1000248008001001240048040000000 (rangeMask 39 120)) = 0x1000248008001001240048000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) = 0x1000000000000000000008000000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 120)) (-28))))) = 0x304a0180c325860a4c900964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m28_39_120
  refine checkKAll_of_dirs (cs1 := [t_m28_39_120_5,t_m28_39_120_6,t_m28_39_120_7,t_m28_39_120_8]) (aBits := [42,54,57,60,72]) (bBits := [87,99,102,105]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m28_39_120_0 ?_; refine checkKDirList_cons_tree ct_m28_39_120_1 ?_; refine checkKDirList_cons_tree ct_m28_39_120_2 ?_; refine checkKDirList_cons_tree ct_m28_39_120_3 ?_; refine checkKDirList_cons_tree ct_m28_39_120_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m28_39_120_5 ?_; refine checkKDirList_cons_tree ct_m28_39_120_6 ?_; refine checkKDirList_cons_tree ct_m28_39_120_7 ?_; refine checkKDirList_cons_tree ct_m28_39_120_8 ?_; rfl

def hp0Cert_m28_39 : List (List CertTree) := [hp1Cert_m28_39_42,hp1Cert_m28_39_54,hp1Cert_m28_39_57,hp1Cert_m28_39_60,hp1Cert_m28_39_72,hp1Cert_m28_39_87,hp1Cert_m28_39_99,hp1Cert_m28_39_102,hp1Cert_m28_39_105,hp1Cert_m28_39_120]

theorem checkHp0_m28_39 : checkHp0Cert (-28) 0x1000248008001001240048040000000 39 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [42,54,57,60,72,87,99,102,105,120] hp0Cert_m28_39 = true := by
  unfold hp0Cert_m28_39
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_39_120 ?_
  rfl

def hp1Cert_m28_42_54 : List CertTree :=
[]

theorem checkHp1_m28_42_54 : checkKAll (-28) (68) 42 54 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 54)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_54 = true := by rfl

def hp1Cert_m28_42_57 : List CertTree :=
[(P 0x6461605e5b)]

theorem checkHp1_m28_42_57 : checkKAll (-28) (71) 42 57 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_57 = true := by rfl

def hp1Cert_m28_42_60 : List CertTree :=
[(K 0x6661605b5a58554b4846),(P 0x827673706967645e5b5a585755524c46)]

theorem checkHp1_m28_42_60 : checkKAll (-28) (74) 42 60 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 60)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_60 = true := by rfl

def hp1Cert_m28_42_72 : List CertTree :=
[(P 0x4846),(P 0x4846)]

theorem checkHp1_m28_42_72 : checkKAll (-28) (86) 42 72 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_72 = true := by rfl

def hp1Cert_m28_42_87 : List CertTree :=
[(P 0x7673676664615b5a58554c4b494643403f3d3a37),(B 0x514f4e46403f3d3c3a37 60 (P 0x55524939) (X 0x604942 (LeafCert.inExtraNotLoss 0 1 [(-52,3),(-37,-3),(-36,-4),(-22,-2)]))),(P 0x8885827b69665a5752),(B 0x4f4e46403f3d3c3a37 60 (P 0x5552514939) (X 0x60514942 (LeafCert.neither [51,66] [(50,[(-52,-1),(-37,1)]),(35,[(-37,1),(-36,-1),(-22,-1)]),(5,[(-37,-1)]),(21,[(-36,-1)])] [51,66] [[(5,1),(35,1),(50,1),(51,1),(81,1),(96,1)],[(5,-1),(21,1),(50,-1),(65,1),(66,1),(80,1),(81,-1),(96,-1)]] 0x100020000000c000800000020 1 [(-52,-2),(-37,-2),(-36,-1),(-22,2)])))]

theorem checkHp1_m28_42_87 : checkKAll (-28) (101) 42 87 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_87 = true := by rfl

def hp1Cert_m28_42_99 : List CertTree :=
[(B 0x998d555246433f3734 60 (B 0x695e5a574f4839 72 (P 0x42) (B 0x45 57 D (K 0))) (B 0x4f39 72 (B 0x58514e42 57 (X 0 LeafCert.inExtraK0) (P 0x4c)) (B 0x7e6442 57 (K 0x4c45) (K 0x5b544536)))),(B 0x5a3f3a 60 (P 0x72665499918a885e5b574f4839) (B 0x6657483d39 54 (B 0x554e4c 72 (P 0x60585449) (P 0x514642)) (B 0x8d55 72 (P 0x63605b585442) (K 0x8a85605b585442)))),(B 0x695e4f4c483f3a 72 (B 0x6057544e4b4642 54 (K 0) (P 0x49)) (B 0x645857524e4642 54 (P 0x45) (K 0x49))),(P 0x57544e4c4b48),(B 0x9d94885e3f3734 60 (P 0x52514f4845) (P 0x6a6657514f483d))]

theorem checkHp1_m28_42_99 : checkKAll (-28) (113) 42 99 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 99)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_99 = true := by rfl

def hp1Cert_m28_42_102 : List CertTree :=
[(B 0x90615a524e4b 60 (P 0x4c48) (P 0x6a66)),(B 0x5a4037363331 60 (P 0x5b555452514e4c48434230) (B 0x69514e4c49423f3a30 72 (X 0 LeafCert.inExtraK0) (X 0x9164 LeafCert.inExtraK0))),(P 0x588d8a69645e55469f9c96665a57524843423631),(B 0x424037363331 60 (P 0x5b5a5752514c484330) (B 0x695a514e4c493f3a30 72 (K 0x8173645446) (K 0x9181645446))),(B 0xa0393331302d 54 (P 0x666360827f6a5a514e4b48423f3c34) (B 0x4c49469f9c99614f34 60 (P 0x665e5748) (P 0x695e5b585748)))]

theorem checkHp1_m28_42_102 : checkKAll (-28) (116) 42 102 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_102 = true := by rfl

def hp1Cert_m28_42_105 : List CertTree :=
[(P 0x605b5a524c4b4543403d),(B 0x524b43403d3c3736312e2b2a282725 87 (B 0x5445 60 (P 0x85634e3f) (P 0x4924)) (B 0 72 (P 0x51885433) (B 0x553330 60 (P 0x4924) (P 0x6764584e42)))),(P 0x4e4b),(B 0x55524e4b4643403d37363331 60 D (P 0x5149423f)),(P 0x4e),(B 0x3d37 60 (B 0x665e574f45423f 57 (P 0x4e46) (B 0x4e46 54 D (P 0x4b))) (P 0x615e5a574f48)),(B 0x494643403a37312e2b2a28251c19 99 (P 0x7c766a69676664615e5b5855524f4c1b) (B 0x4c3618 54 (P 0x5b5855524b3c) (P 0x615b5855524b3c)))]

theorem checkHp1_m28_42_105 : checkKAll (-28) (119) 42 105 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 105)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_105 = true := by rfl

private abbrev v_m28_42_120_0 := verifyTree (-28) (134) 42 120 12 false (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) 
def t_m28_42_120_0l : CertTree := (B 0x3c36 99 (P 0x6961453d) (P 0x645452453d))
theorem ct_m28_42_120_0l : v_m28_42_120_0 25 0x1000000000000000240040000000000 0x1000248008001001240040000000000 0x200001808325060a0c908920020000 0x200000800000000008008020020000 [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0l = true := by rfl
def t_m28_42_120_0rll : CertTree := (P 0x64544b3f3c36)
theorem ct_m28_42_120_0rll : v_m28_42_120_0 23 0x1000200000000001040040000000000 0x1000248008001001040040000000000 0x200001808305020a0c908920020000 0x200000800300020008108120020000 [(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)] t_m28_42_120_0rll = true :=
  verifyTree_P (Pr1 := 0x1000200000000001040040000000000) (Pc1 := 0x1000248008001001040040000000000) (rem1 := 0x1808305020a0c808800000000) (m1 := 0x800300020008008000000000) (c1 := [(0x200020000000000000000,0),(0x800100000008008000000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m28_42_120_0rlrl : CertTree := (P 0x64615e574f483d3927)
theorem ct_m28_42_120_0rlrl : v_m28_42_120_0 22 0x1000208000000000040040000000000 0x1000248008001000040040000000000 0x200001808305020a0c908920020000 0x200000800304020208108120020000 [(0x4000200000000000000,0),(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)] t_m28_42_120_0rlrl = true :=
  verifyTree_P (Pr1 := 0x1000208000000000040040000000000) (Pc1 := 0x1000248008001000040040000000000) (rem1 := 0x200001808305020a0c908920020000) (m1 := 0x200000800304020208108120020000) (c1 := [(0x4000200000000000000,0),(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)]) (m2 := 0) (c2 := []) rfl rfl
def t_m28_42_120_0rlrr : CertTree := (P 0x8267615b4c4b3d27)
theorem ct_m28_42_120_0rlrr : v_m28_42_120_0 22 0x1000200000000000040040000000000 0x1000240008001000040040000000000 0x200001808305020a0c908920020000 0x200000800304020208108120020000 [(0x4000200000000000000,0),(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)] t_m28_42_120_0rlrr = true :=
  verifyTree_P (Pr1 := 0x1000200000000000040040000000000) (Pc1 := 0x1000240008001000040040000000000) (rem1 := 0x200001808305020a0c908920020000) (m1 := 0x200000800304020208108120020000) (c1 := [(0x4000200000000000000,0),(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)]) (m2 := 0) (c2 := []) rfl rfl
def t_m28_42_120_0rlr : CertTree := (B 0x5a 99 t_m28_42_120_0rlrl t_m28_42_120_0rlrr)
theorem ct_m28_42_120_0rlr : v_m28_42_120_0 23 0x1000200000000000040040000000000 0x1000248008001000040040000000000 0x200001808305020a0c908920020000 0x200000800300020008108120020000 [(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)] t_m28_42_120_0rlr = true :=
  verifyTree_B (Pr1 := 0x1000200000000000040040000000000) (Pc1 := 0x1000248008001000040040000000000) (rem1 := 0x200001808305020a0c908920020000) (m1 := 0x200000800300020008108120020000) (c1 := [(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)]) (r2 := 0x200001808305020a0c908920020000) (m2 := 0x200000800304020208108120020000) (c2 := [(0x4000200000000000000,0),(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)]) rfl rfl rfl ct_m28_42_120_0rlrl ct_m28_42_120_0rlrr
def t_m28_42_120_0rl : CertTree := (B 0x5243372d21 60 t_m28_42_120_0rll t_m28_42_120_0rlr)
theorem ct_m28_42_120_0rl : v_m28_42_120_0 24 0x1000200000000000040040000000000 0x1000248008001001040040000000000 0x200001808325060a0c908920020000 0x200000800000000008008020020000 [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0rl = true :=
  verifyTree_B (Pr1 := 0x1000200000000000040040000000000) (Pc1 := 0x1000248008001001040040000000000) (rem1 := 0x200001808305060a0c908920020000) (m1 := 0x200000800000000008008020020000) (c1 := [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) (r2 := 0x200001808305020a0c908920020000) (m2 := 0x200000800300020008108120020000) (c2 := [(0x200020000000000000000,0),(0x800100000008008000000000,0),(0x200000000000000000000020020000,0x100100000000)]) rfl rfl rfl ct_m28_42_120_0rll ct_m28_42_120_0rlr
def t_m28_42_120_0rrll : CertTree := D
theorem ct_m28_42_120_0rrll : v_m28_42_120_0 22 0x1000048000000000040040000000000 0x1000048008001001040040000000000 0x200001800024000208808820020000 0x200001800004000008008020020000 [(0x200001800004000008008020020000,0)] t_m28_42_120_0rrll = true := by rfl
def t_m28_42_120_0rrlr : CertTree := (B 0x63 72 (P 0x4230) (B 0x30 87 (P 0x33) (B 0 60 (K 0x3a24) (K 0x3a24))))
theorem ct_m28_42_120_0rrlr : v_m28_42_120_0 22 0x1000008000000000040040000000000 0x1000008008001001040040000000000 0x200001800024000208808820020000 0x200001800004000008008020020000 [(0x200001800004000008008020020000,0)] t_m28_42_120_0rrlr = true := by rfl
def t_m28_42_120_0rrl : CertTree := (B 0x8e8b7869573d27 102 t_m28_42_120_0rrll t_m28_42_120_0rrlr)
theorem ct_m28_42_120_0rrl : v_m28_42_120_0 23 0x1000008000000000040040000000000 0x1000048008001001040040000000000 0x200001808225020a0c808820020000 0x200000808200020808008020020000 [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0rrl = true :=
  verifyTree_B (Pr1 := 0x1000008000000000040040000000000) (Pc1 := 0x1000048008001001040040000000000) (rem1 := 0x200001808225020a0c808820020000) (m1 := 0x200000808200020808008020020000) (c1 := [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) (r2 := 0x200001800024000208808820020000) (m2 := 0x200001800004000008008020020000) (c2 := [(0x200001800004000008008020020000,0)]) rfl rfl rfl ct_m28_42_120_0rrll ct_m28_42_120_0rrlr
def t_m28_42_120_0rrrl : CertTree := (P 0x493633)
theorem ct_m28_42_120_0rrrl : v_m28_42_120_0 22 0x1000000008000000040040000000000 0x1000040008001001040040000000000 0x200000808220020a08808820020000 0x200000808200020808008020020000 [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0rrrl = true := by rfl
def t_m28_42_120_0rrrr : CertTree := (B 0 60 (B 0x665e5a48 72 (P 0x54) (B 0x5854 102 (P 0x24) (K 0x3a))) (B 0x54a08a665a 102 (P 0x24) (B 0x3a 72 (P 0x4230) (K 0x30))))
theorem ct_m28_42_120_0rrrr : v_m28_42_120_0 22 0x1000000000000000040040000000000 0x1000040000001001040040000000000 0x200000808220020a08808820020000 0x200000808200020808008020020000 [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0rrrr = true := by rfl
def t_m28_42_120_0rrr : CertTree := (B 0x614b3d27 87 t_m28_42_120_0rrrl t_m28_42_120_0rrrr)
theorem ct_m28_42_120_0rrr : v_m28_42_120_0 23 0x1000000000000000040040000000000 0x1000040008001001040040000000000 0x200001808225020a0c808820020000 0x200000808200020808008020020000 [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0rrr = true :=
  verifyTree_B (Pr1 := 0x1000000000000000040040000000000) (Pc1 := 0x1000040008001001040040000000000) (rem1 := 0x200001808225020a0c808820020000) (m1 := 0x200000808200020808008020020000) (c1 := [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) (r2 := 0x200000808220020a08808820020000) (m2 := 0x200000808200020808008020020000) (c2 := [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) rfl rfl rfl ct_m28_42_120_0rrrl ct_m28_42_120_0rrrr
def t_m28_42_120_0rr : CertTree := (B 0x52433c372d21 99 t_m28_42_120_0rrl t_m28_42_120_0rrr)
theorem ct_m28_42_120_0rr : v_m28_42_120_0 24 0x1000000000000000040040000000000 0x1000048008001001040040000000000 0x200001808325060a0c908920020000 0x200000800000000008008020020000 [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0rr = true :=
  verifyTree_B (Pr1 := 0x1000000000000000040040000000000) (Pc1 := 0x1000048008001001040040000000000) (rem1 := 0x200001808325060a0c908920020000) (m1 := 0x200000800000000008008020020000) (c1 := [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) (r2 := 0x200001808225020a0c808820020000) (m2 := 0x200000808200020808008020020000) (c2 := [(0x200020000000000000000,0),(0x8000000800000000000000,0),(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) rfl rfl rfl ct_m28_42_120_0rrl ct_m28_42_120_0rrr
def t_m28_42_120_0r : CertTree := (B 0 105 t_m28_42_120_0rl t_m28_42_120_0rr)
theorem ct_m28_42_120_0r : v_m28_42_120_0 25 0x1000000000000000040040000000000 0x1000248008001001040040000000000 0x200001808325060a0c908920020000 0x200000800000000008008020020000 [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)] t_m28_42_120_0r = true :=
  verifyTree_B (Pr1 := 0x1000000000000000040040000000000) (Pc1 := 0x1000248008001001040040000000000) (rem1 := 0x200001808325060a0c908920020000) (m1 := 0x200000800000000008008020020000) (c1 := [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) (r2 := 0x200001808325060a0c908920020000) (m2 := 0x200000800000000008008020020000) (c2 := [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) rfl rfl rfl ct_m28_42_120_0rl ct_m28_42_120_0rr
def t_m28_42_120_0 : CertTree := (B 0x4034312a281f 57 t_m28_42_120_0l t_m28_42_120_0r)
theorem ct_m28_42_120_0 : v_m28_42_120_0 26 0x1000000000000000040040000000000 0x1000248008001001240040000000000 0x20020180c325860a0c908960020000 0x200000000000000000000000020000 [(0x200000000000000000000000020000,0)] t_m28_42_120_0 = true :=
  verifyTree_B (Pr1 := 0x1000000000000000040040000000000) (Pc1 := 0x1000248008001001240040000000000) (rem1 := 0x20020180c325860a0c908960020000) (m1 := 0x200000000000000000000000020000) (c1 := [(0x200000000000000000000000020000,0)]) (r2 := 0x200001808325060a0c908920020000) (m2 := 0x200000800000000008008020020000) (c2 := [(0x800000000008008000000000,0),(0x200000000000000000000020020000,0)]) rfl rfl rfl ct_m28_42_120_0l ct_m28_42_120_0r
theorem ct_m28_42_120_0_k : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 54 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_42_120_0 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000000000000000040040000000000) (Pc2 := 0x1000248008001001240040000000000) (r2 := 0x304a0180c325860a0c908960220000) (m2 := 0) (c2 := []) (r3 := 0x20020180c325860a0c908960020000) (m3 := 0x200000000000000000000000020000) (c3 := [(0x200000000000000000000000020000,0)]) rfl rfl rfl ct_m28_42_120_0
private abbrev v_m28_42_120_1 := verifyTree (-28) (134) 42 120 15 false (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) 
def t_m28_42_120_1ll : CertTree := D
theorem ct_m28_42_120_1ll : v_m28_42_120_1 24 0x1000008000000001200040000000000 0x1000048008001001200040000000000 0x200001800024000040808900020000 0x200001800004000040008100020000 [(0x200001800004000040008100020000,0)] t_m28_42_120_1ll = true := by rfl
def t_m28_42_120_1lr : CertTree := (B 0x39 72 (P 0x4630) (B 0x30 102 D (B 0x3a 87 (P 0x33) (K 0))))
theorem ct_m28_42_120_1lr : v_m28_42_120_1 24 0x1000008000000000200040000000000 0x1000048008001000200040000000000 0x200001800024000040808900020000 0x200001800004000040008100020000 [(0x200001800004000040008100020000,0)] t_m28_42_120_1lr = true := by rfl
def t_m28_42_120_1l : CertTree := (B 0x9f69665e574b483d27 60 t_m28_42_120_1ll t_m28_42_120_1lr)
theorem ct_m28_42_120_1l : v_m28_42_120_1 25 0x1000008000000000200040000000000 0x1000048008001001200040000000000 0x200001808125020044808900020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1l = true :=
  verifyTree_B (Pr1 := 0x1000008000000000200040000000000) (Pc1 := 0x1000048008001001200040000000000) (rem1 := 0x200001808125020044808900020000) (m1 := 0x200000800000000000008100020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) (r2 := 0x200001800024000040808900020000) (m2 := 0x200001800004000040008100020000) (c2 := [(0x200001800004000040008100020000,0)]) rfl rfl rfl ct_m28_42_120_1ll ct_m28_42_120_1lr
def t_m28_42_120_1rl : CertTree := (B 0x4c3f 72 (P 0x514642) (P 0x514e46))
theorem ct_m28_42_120_1rl : v_m28_42_120_1 24 0x1000000000000001200040000000000 0x1000040008001001200040000000000 0x200000808121020044808900020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rl = true := by rfl
def t_m28_42_120_1rrl : CertTree := (P 0x646054423f3a3624)
theorem ct_m28_42_120_1rrl : v_m28_42_120_1 23 0x1000040000000000200040000000000 0x1000040008001000200040000000000 0x200000808121020044808900020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rrl = true :=
  verifyTree_P (Pr1 := 0x1000040000000000200040000000000) (Pc1 := 0x1000040008001000200040000000000) (rem1 := 0x200000808121020044808900020000) (m1 := 0x200000800000000000008100020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m28_42_120_1rrrl : CertTree := (P 0x4e493f33)
theorem ct_m28_42_120_1rrrl : v_m28_42_120_1 22 0x1000000008000000200040000000000 0x1000000008001000200040000000000 0x200000808101020044808100020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rrrl = true := by rfl
def t_m28_42_120_1rrrrl : CertTree := (P 0x6458554230)
theorem ct_m28_42_120_1rrrrl : v_m28_42_120_1 21 0x1000000000001000200040000000000 0x1000000000001000200040000000000 0x200000800100020040808100020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rrrrl = true := by rfl
def t_m28_42_120_1rrrrr : CertTree := (K 0x6751464230)
theorem ct_m28_42_120_1rrrrr : v_m28_42_120_1 21 0x1000000000000000200040000000000 0x1000000000000000200040000000000 0x200000800100020040808100020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rrrrr = true :=
  verifyTree_K (Pr1 := 0x1000000000000000200040000000000) (Pc1 := 0x1000000000000000200040000000000) (rem1 := 0x200000800100020040808100020000) (m1 := 0x200000800000000000008100020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) (r2 := 0x200000800000000040008100020000) (m2 := 0x200000800000000040008100020000) (c2 := [(0x200000800000000040008100020000,0)]) rfl rfl rfl
def t_m28_42_120_1rrrr : CertTree := (B 0x493f33 72 t_m28_42_120_1rrrrl t_m28_42_120_1rrrrr)
theorem ct_m28_42_120_1rrrr : v_m28_42_120_1 22 0x1000000000000000200040000000000 0x1000000000001000200040000000000 0x200000808101020044808100020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rrrr = true :=
  verifyTree_B (Pr1 := 0x1000000000000000200040000000000) (Pc1 := 0x1000000000001000200040000000000) (rem1 := 0x200000808101020044808100020000) (m1 := 0x200000800000000000008100020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) (r2 := 0x200000800100020040808100020000) (m2 := 0x200000800000000000008100020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) rfl rfl rfl ct_m28_42_120_1rrrrl ct_m28_42_120_1rrrrr
def t_m28_42_120_1rrr : CertTree := (B 0x3a24 87 t_m28_42_120_1rrrl t_m28_42_120_1rrrr)
theorem ct_m28_42_120_1rrr : v_m28_42_120_1 23 0x1000000000000000200040000000000 0x1000000008001000200040000000000 0x200000808121020044808900020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rrr = true :=
  verifyTree_B (Pr1 := 0x1000000000000000200040000000000) (Pc1 := 0x1000000008001000200040000000000) (rem1 := 0x200000808121020044808900020000) (m1 := 0x200000800000000000008100020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) (r2 := 0x200000808101020044808100020000) (m2 := 0x200000800000000000008100020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) rfl rfl rfl ct_m28_42_120_1rrrl ct_m28_42_120_1rrrr
def t_m28_42_120_1rr : CertTree := (B 0 102 t_m28_42_120_1rrl t_m28_42_120_1rrr)
theorem ct_m28_42_120_1rr : v_m28_42_120_1 24 0x1000000000000000200040000000000 0x1000040008001000200040000000000 0x200000808121020044808900020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1rr = true :=
  verifyTree_B (Pr1 := 0x1000000000000000200040000000000) (Pc1 := 0x1000040008001000200040000000000) (rem1 := 0x200000808121020044808900020000) (m1 := 0x200000800000000000008100020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) (r2 := 0x200000808121020044808900020000) (m2 := 0x200000800000000000008100020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) rfl rfl rfl ct_m28_42_120_1rrl ct_m28_42_120_1rrr
def t_m28_42_120_1r : CertTree := (B 0x3d27 60 t_m28_42_120_1rl t_m28_42_120_1rr)
theorem ct_m28_42_120_1r : v_m28_42_120_1 25 0x1000000000000000200040000000000 0x1000040008001001200040000000000 0x200001808125020044808900020000 0x200000800000000000008100020000 [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)] t_m28_42_120_1r = true :=
  verifyTree_B (Pr1 := 0x1000000000000000200040000000000) (Pc1 := 0x1000040008001001200040000000000) (rem1 := 0x200001808125020044808900020000) (m1 := 0x200000800000000000008100020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) (r2 := 0x200000808121020044808900020000) (m2 := 0x200000800000000000008100020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) rfl rfl rfl ct_m28_42_120_1rl ct_m28_42_120_1rr
def t_m28_42_120_1 : CertTree := (B 0x5243403c34312d28 99 t_m28_42_120_1l t_m28_42_120_1r)
theorem ct_m28_42_120_1 : v_m28_42_120_1 26 0x1000000000000000200040000000000 0x1000048008001001200040000000000 0x20000180c32586084c908900020000 0x200000000000000000000100020000 [(0x200000000000000000000100020000,0)] t_m28_42_120_1 = true :=
  verifyTree_B (Pr1 := 0x1000000000000000200040000000000) (Pc1 := 0x1000048008001001200040000000000) (rem1 := 0x20000180c32586084c908900020000) (m1 := 0x200000000000000000000100020000) (c1 := [(0x200000000000000000000100020000,0)]) (r2 := 0x200001808125020044808900020000) (m2 := 0x200000800000000000008100020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000100020000,0)]) rfl rfl rfl ct_m28_42_120_1l ct_m28_42_120_1r
theorem ct_m28_42_120_1_k : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 57 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_42_120_1 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000000000000000200040000000000) (Pc2 := 0x1000048008001001200040000000000) (r2 := 0x304a0180c32586084c908944220000) (m2 := 0) (c2 := []) (r3 := 0x20000180c32586084c908900020000) (m3 := 0x200000000000000000000100020000) (c3 := [(0x200000000000000000000100020000,0)]) rfl rfl rfl ct_m28_42_120_1
private abbrev v_m28_42_120_2 := verifyTree (-28) (134) 42 120 18 false (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) 
def t_m28_42_120_2ll : CertTree := D
theorem ct_m28_42_120_2ll : v_m28_42_120_2 24 0x1000008000000001200040000000000 0x1000208008001001200040000000000 0x200201808105020a40908820020000 0x200201808005020a00108820020000 [(0x8000000000100000000000,0),(0x200001800004000200008800020000,0),(0x1000800000000000000,0),(0x200000000020000000020000000,0)] t_m28_42_120_2ll = true := by rfl
def t_m28_42_120_2lr : CertTree := (B 0x635a4c372d 72 (P 0x4230) (B 0x30 87 (P 0x33) (K 0)))
theorem ct_m28_42_120_2lr : v_m28_42_120_2 24 0x1000008000000001000040000000000 0x1000208008001001000040000000000 0x200201808105020a40908820020000 0x200201808005020a00108820020000 [(0x8000000000100000000000,0),(0x200001800004000200008800020000,0),(0x1000800000000000000,0),(0x200000000020000000020000000,0)] t_m28_42_120_2lr = true := by rfl
def t_m28_42_120_2l : CertTree := (B 0x9c69615e574f483d27 57 t_m28_42_120_2ll t_m28_42_120_2lr)
theorem ct_m28_42_120_2l : v_m28_42_120_2 25 0x1000008000000001000040000000000 0x1000208008001001200040000000000 0x200201808125020a44908820020000 0x200200800000000000008820020000 [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_m28_42_120_2l = true :=
  verifyTree_B (Pr1 := 0x1000008000000001000040000000000) (Pc1 := 0x1000208008001001200040000000000) (rem1 := 0x200201808125020a44908820020000) (m1 := 0x200200800000000000008820020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200201808105020a40908820020000) (m2 := 0x200201808005020a00108820020000) (c2 := [(0x8000000000100000000000,0),(0x200001800004000200008800020000,0),(0x1000800000000000000,0),(0x200000000020000000020000000,0)]) rfl rfl rfl ct_m28_42_120_2ll ct_m28_42_120_2lr
def t_m28_42_120_2rl : CertTree := (P 0x5b45)
theorem ct_m28_42_120_2rl : v_m28_42_120_2 24 0x1000000008000001000040000000000 0x1000200008001001200040000000000 0x200000808101020244808800020000 0x200000800000000200008800020000 [(0x800000000200008000000000,0),(0x200000000000000000000800020000,0)] t_m28_42_120_2rl = true := by rfl
def t_m28_42_120_2rrl : CertTree := (P 0x555149463733)
theorem ct_m28_42_120_2rrl : v_m28_42_120_2 23 0x1000000000000001200040000000000 0x1000200000001001200040000000000 0x200000808101020244808800020000 0x200000800000000200008800020000 [(0x800000000200008000000000,0),(0x200000000000000000000800020000,0)] t_m28_42_120_2rrl = true :=
  verifyTree_P (Pr1 := 0x1000200000000001200040000000000) (Pc1 := 0x1000200000001001200040000000000) (rem1 := 0x200000008101020044800800020000) (m1 := 0x200000000000000000000800020000) (c1 := [(0x200000000000000000000800020000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m28_42_120_2rrr : CertTree := (B 0x493f3733 72 (X 0x605446 LeafCert.inExtraK0) (K 0x4e464230))
theorem ct_m28_42_120_2rrr : v_m28_42_120_2 23 0x1000000000000001000040000000000 0x1000200000001001000040000000000 0x200000808101020244808800020000 0x200000800000000200008800020000 [(0x800000000200008000000000,0),(0x200000000000000000000800020000,0)] t_m28_42_120_2rrr = true := by rfl
def t_m28_42_120_2rr : CertTree := (B 0 57 t_m28_42_120_2rrl t_m28_42_120_2rrr)
theorem ct_m28_42_120_2rr : v_m28_42_120_2 24 0x1000000000000001000040000000000 0x1000200000001001200040000000000 0x200000808101020244808800020000 0x200000800000000200008800020000 [(0x800000000200008000000000,0),(0x200000000000000000000800020000,0)] t_m28_42_120_2rr = true :=
  verifyTree_B (Pr1 := 0x1000000000000001000040000000000) (Pc1 := 0x1000200000001001200040000000000) (rem1 := 0x200000808101020244808800020000) (m1 := 0x200000800000000200008800020000) (c1 := [(0x800000000200008000000000,0),(0x200000000000000000000800020000,0)]) (r2 := 0x200000808101020244808800020000) (m2 := 0x200000800000000200008800020000) (c2 := [(0x800000000200008000000000,0),(0x200000000000000000000800020000,0)]) rfl rfl rfl ct_m28_42_120_2rrl ct_m28_42_120_2rrr
def t_m28_42_120_2r : CertTree := (B 0x9c695e5a4c3d27 87 t_m28_42_120_2rl t_m28_42_120_2rr)
theorem ct_m28_42_120_2r : v_m28_42_120_2 25 0x1000000000000001000040000000000 0x1000200008001001200040000000000 0x200201808125020a44908820020000 0x200200800000000000008820020000 [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_m28_42_120_2r = true :=
  verifyTree_B (Pr1 := 0x1000000000000001000040000000000) (Pc1 := 0x1000200008001001200040000000000) (rem1 := 0x200201808125020a44908820020000) (m1 := 0x200200800000000000008820020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200000808101020244808800020000) (m2 := 0x200000800000000200008800020000) (c2 := [(0x800000000200008000000000,0),(0x200000000000000000000800020000,0)]) rfl rfl rfl ct_m28_42_120_2rl ct_m28_42_120_2rr
def t_m28_42_120_2 : CertTree := (B 0x524340343128 99 t_m28_42_120_2l t_m28_42_120_2r)
theorem ct_m28_42_120_2 : v_m28_42_120_2 26 0x1000000000000001000040000000000 0x1000208008001001200040000000000 0x20020180c325860a4c908820020000 0x200200000000000000000820020000 [(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_m28_42_120_2 = true :=
  verifyTree_B (Pr1 := 0x1000000000000001000040000000000) (Pc1 := 0x1000208008001001200040000000000) (rem1 := 0x20020180c325860a4c908820020000) (m1 := 0x200200000000000000000820020000) (c1 := [(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200201808125020a44908820020000) (m2 := 0x200200800000000000008820020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_m28_42_120_2l ct_m28_42_120_2r
theorem ct_m28_42_120_2_k : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 60 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_42_120_2 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000000000000001000040000000000) (Pc2 := 0x1000208008001001200040000000000) (r2 := 0x304a0180c325860a4c908864220000) (m2 := 0) (c2 := []) (r3 := 0x20020180c325860a4c908820020000) (m3 := 0x200200000000000000000820020000) (c3 := [(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_m28_42_120_2
def t_m28_42_120_3 : CertTree := (B 0x43403d3c363431 60 (B 0x6a63544e4c453a 57 D (P 0x605546)) (B 0x6a4e4c3a 57 (P 0x604637) (P 0x60464237)))
theorem ct_m28_42_120_3 : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 72 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) false t_m28_42_120_3 = true := by rfl
def t_m28_42_120_4 : CertTree := (P 0x977b6a4b43403d3634)
theorem ct_m28_42_120_4 : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 87 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_42_120_4 = true := by rfl
private abbrev v_m28_42_120_5 := verifyTree (-28) (134) 42 120 21 true (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) 
def t_m28_42_120_5l : CertTree := (P 0x4b33)
theorem ct_m28_42_120_5l : v_m28_42_120_5 25 0x1000008008000000000040000000000 0x1000248008001001200040000000000 0x200201808125020a40908020020000 0x200201800004020000008020020000 [(0x200001800004000000008000020000,0),(0x200000000020000000020000000,0)] t_m28_42_120_5l = true := by rfl
def t_m28_42_120_5rl : CertTree := (P 0x36)
theorem ct_m28_42_120_5rl : v_m28_42_120_5 24 0x1000008000000000200040000000000 0x1000248000001001200040000000000 0x200001800124000240808000020000 0x200001800004000000008000020000 [(0x200001800004000000008000020000,0)] t_m28_42_120_5rl = true := by rfl
def t_m28_42_120_5rr : CertTree := (B 0x6637 60 D (B 0x4f3a 72 (P 0x4230) (K 0x30)))
theorem ct_m28_42_120_5rr : v_m28_42_120_5 24 0x1000008000000000000040000000000 0x1000248000001001000040000000000 0x200001800124000240808000020000 0x200001800004000000008000020000 [(0x200001800004000000008000020000,0)] t_m28_42_120_5rr = true := by rfl
def t_m28_42_120_5r : CertTree := (B 0x695e3ca933 57 t_m28_42_120_5rl t_m28_42_120_5rr)
theorem ct_m28_42_120_5r : v_m28_42_120_5 25 0x1000008000000000000040000000000 0x1000248000001001200040000000000 0x200201808125020a40908020020000 0x200201800004020000008020020000 [(0x200001800004000000008000020000,0),(0x200000000020000000020000000,0)] t_m28_42_120_5r = true :=
  verifyTree_B (Pr1 := 0x1000008000000000000040000000000) (Pc1 := 0x1000248000001001200040000000000) (rem1 := 0x200201808125020a40908020020000) (m1 := 0x200201800004020000008020020000) (c1 := [(0x200001800004000000008000020000,0),(0x200000000020000000020000000,0)]) (r2 := 0x200001800124000240808000020000) (m2 := 0x200001800004000000008000020000) (c2 := [(0x200001800004000000008000020000,0)]) rfl rfl rfl ct_m28_42_120_5rl ct_m28_42_120_5rr
def t_m28_42_120_5 : CertTree := (B 0x8e615752433d343128 87 t_m28_42_120_5l t_m28_42_120_5r)
theorem ct_m28_42_120_5 : v_m28_42_120_5 26 0x1000008000000000000040000000000 0x1000248008001001200040000000000 0x20020180c325060a4c908020020000 0x200201000000000000000020020000 [(0x200001000000000000000000020000,0),(0x200000000000000000020000000,0)] t_m28_42_120_5 = true :=
  verifyTree_B (Pr1 := 0x1000008000000000000040000000000) (Pc1 := 0x1000248008001001200040000000000) (rem1 := 0x20020180c325060a4c908020020000) (m1 := 0x200201000000000000000020020000) (c1 := [(0x200001000000000000000000020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200201808125020a40908020020000) (m2 := 0x200201800004020000008020020000) (c2 := [(0x200001800004000000008000020000,0),(0x200000000020000000020000000,0)]) rfl rfl rfl ct_m28_42_120_5l ct_m28_42_120_5r
theorem ct_m28_42_120_5_k : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 99 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_42_120_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000008000000000000040000000000) (Pc2 := 0x1000248008001001200040000000000) (r2 := 0x304a0180c325060a4c908964220000) (m2 := 0) (c2 := []) (r3 := 0x20020180c325060a4c908020020000) (m3 := 0x200201000000000000000020020000) (c3 := [(0x200001000000000000000000020000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_m28_42_120_5
def t_m28_42_120_6 : CertTree := (B 0x3ca95a524340343128 57 (P 0x615b49463a3736) (P 0x64636054423f36))
theorem ct_m28_42_120_6 : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 102 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_42_120_6 = true := by rfl
def t_m28_42_120_7 : CertTree := (B 0x5a5243403c34312d28 99 (P 0x584c4b48463d27) (B 0x27 60 (B 0x3f 72 (P 0x514e4642) (B 0x67604e46 87 D (P 0x51))) (B 0 102 (P 0x544c423f3a3624) (B 0x3a24 87 (P 0x6a6360544933) (B 0x9f60493f33 72 (P 0x64584e42) (P 0x51464230))))))
theorem ct_m28_42_120_7 : checkOneKTree (-28) (134) 42 120 0x1000248008001001240040000000000 0x1000000000000000000040000000000 0x304a0180c325860a4c908964220000 105 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) true t_m28_42_120_7 = true := by rfl
def hp1Cert_m28_42_120 : List CertTree := [t_m28_42_120_0,t_m28_42_120_1,t_m28_42_120_2,t_m28_42_120_3,t_m28_42_120_4,t_m28_42_120_5,t_m28_42_120_6,t_m28_42_120_7]

theorem checkHp1_m28_42_120 : checkKAll (-28) (134) 42 120 (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 120)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_42_120 = true := by
  have hPc : (Nat.land 0x1000248008001001240048040000000 (rangeMask 42 120)) = 0x1000248008001001240040000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) = 0x1000000000000000000040000000000 := by rfl
  have hRem : (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (-28))))) = 0x304a0180c325860a4c908964220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m28_42_120
  refine checkKAll_of_dirs (cs1 := [t_m28_42_120_4,t_m28_42_120_5,t_m28_42_120_6,t_m28_42_120_7]) (aBits := [54,57,60,72]) (bBits := [87,99,102,105]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m28_42_120_0_k ?_; refine checkKDirList_cons_tree ct_m28_42_120_1_k ?_; refine checkKDirList_cons_tree ct_m28_42_120_2_k ?_; refine checkKDirList_cons_tree ct_m28_42_120_3 ?_; rfl
  · refine checkKDirList_cons_tree ct_m28_42_120_4 ?_; refine checkKDirList_cons_tree ct_m28_42_120_5_k ?_; refine checkKDirList_cons_tree ct_m28_42_120_6 ?_; refine checkKDirList_cons_tree ct_m28_42_120_7 ?_; rfl

def hp0Cert_m28_42 : List (List CertTree) := [hp1Cert_m28_42_54,hp1Cert_m28_42_57,hp1Cert_m28_42_60,hp1Cert_m28_42_72,hp1Cert_m28_42_87,hp1Cert_m28_42_99,hp1Cert_m28_42_102,hp1Cert_m28_42_105,hp1Cert_m28_42_120]

theorem checkHp0_m28_42 : checkHp0Cert (-28) 0x1000248008001001240048040000000 42 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [54,57,60,72,87,99,102,105,120] hp0Cert_m28_42 = true := by
  unfold hp0Cert_m28_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_42_120 ?_
  rfl

def hp1Cert_m28_54_60 : List CertTree :=
[]

theorem checkHp1_m28_54_60 : checkKAll (-28) (86) 54 60 (Nat.land 0x1000248008001001240048040000000 (rangeMask 54 60)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 60)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_54_60 = true := by rfl

def hp1Cert_m28_54_72 : List CertTree :=
[(B 0x6155494645433d3c37 60 (P 0x5e5b54514f4c484239) D),(X 0x7666615e5a514f4e4c49484643 (LeafCert.neither [35] [(65,[(-39,-1),(-33,-2),(-21,2)]),(39,[(-21,1)]),(11,[(-55,-1),(-37,1)]),(17,[(-37,1)]),(21,[(-33,-1)])] [65] [[(11,1),(17,2),(21,1),(29,-2),(35,-1),(39,3),(51,-1),(57,-2),(59,1),(65,2),(71,-1),(77,1),(81,1),(87,1)]] 0 2 [(-55,-5),(-39,-4),(-37,4),(-33,2)]))]

theorem checkHp1_m28_54_72 : checkKAll (-28) (98) 54 72 (Nat.land 0x1000248008001001240048040000000 (rangeMask 54 72)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 72)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 72)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_54_72 = true := by rfl

def hp1Cert_m28_54_87 : List CertTree :=
[(P 0x666484696761554e4c4b4946),(P 0x786a676463605a5754514e4c4b454342403f)]

theorem checkHp1_m28_54_87 : checkKAll (-28) (113) 54 87 (Nat.land 0x1000248008001001240048040000000 (rangeMask 54 87)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_54_87 = true := by rfl

def hp1Cert_m28_54_99 : List CertTree :=
[(B 0x61524b45423c39 60 (B 0x666054514c4843 72 (P 0x46) (P 0x5b4f)) (P 0x645b584c49463a)),(B 0x615a57524b484643423d3c3a 72 (P 0x5b584f4e) (B 0x726660584f 87 (P 0x3f) (K 0))),(P 0x6a635b5a5852514e494846),(P 0x5e5a5552514e4b)]

theorem checkHp1_m28_54_99 : checkKAll (-28) (125) 54 99 (Nat.land 0x1000248008001001240048040000000 (rangeMask 54 99)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_54_99 = true := by rfl

def hp1Cert_m28_54_102 : List CertTree :=
[(P 0x856a605491676664615b5855524c4946433d3a373634312b2a2825),(B 0x8e66615246433d3a3734312e2a2825 57 (P 0x27) (B 0x675a58554c4b3936 72 (P 0x30) (P 0x5e4e423c))),(B 0x6a90876664615e52514e4c43423c3a373431 57 D (K 0x544533)),(B 0x6a615e5b524c4b433f 57 (B 0x55 72 (X 0x8276726763 (LeafCert.neitherK0 [(21,[(-63,1),(-48,-1)])])) (P 0x54453a)) (B 0x6755 72 (P 0x453a) (P 0x54514946))),(B 0xa3676664615b5855524c4946433d3a373634312b2a282725 60 (P 0x48454239) (P 0x24))]

theorem checkHp1_m28_54_102 : checkKAll (-28) (128) 54 102 (Nat.land 0x1000248008001001240048040000000 (rangeMask 54 102)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_54_102 = true := by rfl

def hp1Cert_m28_54_105 : List CertTree :=
[(B 0x5a4c3c2825 99 (B 0x614b453f3634333027 60 (P 0x675b555246432b) (P 0x52514e4342403d2e)) (B 0x3634 60 (P 0x8584766f6a6966615b574b453f3d332e24) D)),(B 0x93846661574b48 57 (P 0x403f) (B 0x605a514c423f 72 (B 0 87 (P 0x55) (P 0x49)) (P 0x4f))),(B 0x613f3c34 57 (P 0x42403a) (P 0x767364499f93875b5a5554524c4633)),(B 0x613f3c34 57 (P 0x85665554524e4c4643403a) (P 0x5a5554514c4b46454233)),(P 0x6a6051949166615a57524b4843),(B 0x614c3c34312d2825 60 (B 0x6a645b5855524946433d3a3937362e 99 (P 0x4224) (P 0x4b45)) (B 0x43 99 (P 0x4846452b27) (P 0x5b5754514e4b45423f3d36333024)))]

theorem checkHp1_m28_54_105 : checkKAll (-28) (131) 54 105 (Nat.land 0x1000248008001001240048040000000 (rangeMask 54 105)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_54_105 = true := by rfl

def hp1Cert_m28_54_120 : List CertTree :=
[(P 0x544e4b48),(B 0x3d3a342e2b2a2825 102 (B 0x8a5a483c36 72 (P 0x6a5e54) (P 0x514e4946)) (B 0x4c 72 (P 0x5554948e885e463c30) (B 0x4630 87 (P 0x5b4b4845) (B 0 99 (B 0x695e574f4839 105 (P 0x524b43423c332d) (K 0x4b43423c332d)) (B 0x948b8469615e5a574f4839 105 (P 0x2d) (K 0x43)))))),(B 0x886a875b5a4c4643423c3a3431 87 (P 0x51) (P 0x585554)),(B 0xa28a66615a57514843423d3c 72 (P 0x4f4645) (B 0x78676046 87 (P 0x54) (K 0))),(P 0x60544e4b484594524c46433c3a3431),(B 0x5a4c3d3a37342e 99 (B 0x847e6f6966615e574948 72 D (B 0x45 87 D (B 0 102 (P 0x30) (K 0)))) (P 0x9a84676661584b4933))]

theorem checkHp1_m28_54_120 : checkKAll (-28) (146) 54 120 (Nat.land 0x1000248008001001240048040000000 (rangeMask 54 120)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (-28))))) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) hp1Cert_m28_54_120 = true := by rfl

def hp0Cert_m28_54 : List (List CertTree) := [hp1Cert_m28_54_60,hp1Cert_m28_54_72,hp1Cert_m28_54_87,hp1Cert_m28_54_99,hp1Cert_m28_54_102,hp1Cert_m28_54_105,hp1Cert_m28_54_120]

theorem checkHp0_m28_54 : checkHp0Cert (-28) 0x1000248008001001240048040000000 54 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [57,60,72,87,99,102,105,120] hp0Cert_m28_54 = true := by
  unfold hp0Cert_m28_54
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_54_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_54_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_54_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_54_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_54_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_54_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m28_54_120 ?_
  rfl

def hp0Cert_m28_57 : List (List CertTree) :=
[[],[(X 0x736a67666058575554524e4c4b494645 (LeafCert.neither [21] [(30,[(-42,1)])] [30] [[(21,1),(30,2),(39,-1),(47,-1),(50,-1),(54,-1),(59,1),(71,1),(74,1),(77,-1),(80,1)]] 0 1 [(-42,1)]))],[(P 0x76726967665a58575552514f4c4948464543403d3a373633)],[(P 0x8b6458578a816a665e5b5a4f49464542403d3a393736342e2b2827),(P 0x6a63605b58575554514c4846403f3d3c3a39373634),(P 0x615e574e4c4842403f3d39373634)],[(P 0x8567588d6a69665e5b57544f4c484645403d3a393736312e2d2b28),(B 0x4f4e42403f3c 60 (P 0x6158574c483d) (X 0x6760583a (LeafCert.inExtraNotLoss 0x100010004000c000800000000 2 [(-52,-3),(-37,1),(-36,-1)]))),(B 0x4f4e42403f3c 60 (P 0x6158574c483d) (X 0x6760583a (LeafCert.inExtraNotLoss 0x1000300020008000800000000 1 [(-52,1),(-51,-3),(-22,-2)]))),(P 0x69665e5b57524c4842403f3d39363331302d27)],[(B 0x5a524f4b4342403f3c 99 (P 0x6966615e574c45) (P 0x6458554946453d)),(B 0x6661524f4c4b434037 60 (P 0x60514e) D),(B 0x666155524f4c4643403f3c37 60 (P 0x36) D),(P 0x615e5a57524c4b46),(B 0x6a5b524f4b4342403f3c 99 (P 0x3d) (P 0x6145))],[(B 0x554f4c49484643403a373634332e2d2524 99 (P 0x45) (P 0x675b5845)),(B 0x5b4f43403c34 87 (P 0x6058514e45423f) (B 0x5851463f 99 (P 0x4b483d36) (P 0x60559f675236))),(P 0x514e4c4b48),(B 0x694c36 87 (P 0x736f6a615e544b4542403f3d) (B 0x63619f847e5e4e42403d 72 (P 0x453c) (K 0x55463c))),(B 0x886a499f9a5b5a524f43403a34 72 D (P 0x45)),(B 0x5a4f43403c34 99 (P 0x4c4b48463d36) (B 0x5236 87 (P 0x9f826360907e6a67) (B 0x9f6460463f 102 (P 0x3a33) (K 0x514942))))]]

theorem checkHp0_m28_57 : checkHp0Cert (-28) 0x1000248008001001240048040000000 57 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [60,72,87,99,102,105,120] hp0Cert_m28_57 = true := by rfl

def hp0Cert_m28_60 : List (List CertTree) :=
[[],[(P 0x6664635b574b4948454342403f3d3c3a393733)],[(P 0x6463605b58575554514f4c483f3d3c3a39373433),(P 0x64635e5b58575554514f4c483f3d3c3a39373433)],[(P 0x6663605e5a5754524c484645433d3c3a393631),(P 0x57555452514c4b4846454342),(P 0x6966615e5b574f484543423f)],[(B 0x876a63605a52514e4b484643423f3d 87 (P 0x40) (P 0x5e)),(P 0x696463605b5552514f48464342403f3d3c3a39),(B 0x6661605a5752514c4b4843423f3d3c3a3934332e2d 87 (P 0x40) (P 0x5e)),(P 0x6963605a5452514b48)],[(B 0x847e5e5b4f4c4946433c3a3734 105 (P 0x67646133) (B 0x766133 102 (P 0x36) (B 0x4e 87 D (B 0 99 D (K 0))))),(P 0x4f4c),(B 0x69605e58574f4c494843423c3a 87 (P 0x3f) (K 0)),(P 0x5855544e4c494843),(B 0x433c3a3734 99 (P 0x5a57524f4b4839) (B 0x8d6057524b4839 87 (P 0x513f) (B 0 102 (P 0x4c36) (X 0 LeafCert.inExtraK0))))]]

theorem checkHp0_m28_60 : checkHp0Cert (-28) 0x1000248008001001240048040000000 60 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [72,87,99,102,105,120] hp0Cert_m28_60 = true := by rfl

def hp0Cert_m28_72 : List (List CertTree) :=
[[(P 0x6664635e5b573f3d)],[(P 0x69666361605754514f4e4c39373634)],[(P 0x645a55545251),(B 0x5a433a3733 99 (P 0x61605452514f4e4c4b3d3934) (P 0x7b6a676463605452514f4e4c4b45423f36))],[(P 0x605b5754514e4b48),(P 0x6a5190636157524f4e4c),(B 0x5a4843 87 (P 0x4e4c4946) (P 0x5452514f4c4946)),(P 0x605b5754514e4b48)]]

theorem checkHp0_m28_72 : checkHp0Cert (-28) 0x1000248008001001240048040000000 72 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [87,99,102,105,120] hp0Cert_m28_72 = true := by rfl

def hp0Cert_m28_87 : List (List CertTree) :=
[[],[(P 0x61605e5b524f4c4b484645)],[(P 0x646160),(B 0x6a676663605754514e4643 99 (P 0x4f4c) (P 0x5855524c))],[(P 0x615e57)]]

theorem checkHp0_m28_87 : checkHp0Cert (-28) 0x1000248008001001240048040000000 87 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [99,102,105,120] hp0Cert_m28_87 = true := by rfl

def hp0Cert_m28_99 : List (List CertTree) :=
[[],[],[(P 0x756a696463605a5755514e),(P 0x61605a58575552)]]

theorem checkHp0_m28_99 : checkHp0Cert (-28) 0x1000248008001001240048040000000 99 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [102,105,120] hp0Cert_m28_99 = true := by rfl

def hp0Cert_m28_102 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m28_102 : checkHp0Cert (-28) 0x1000248008001001240048040000000 102 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [105,120] hp0Cert_m28_102 = true := by rfl

def hp0Cert_m28_105 : List (List CertTree) :=
[[]]

theorem checkHp0_m28_105 : checkHp0Cert (-28) 0x1000248008001001240048040000000 105 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [120] hp0Cert_m28_105 = true := by rfl

def hp0Cert_m28_120 : List (List CertTree) :=
[]

theorem checkHp0_m28_120 : checkHp0Cert (-28) 0x1000248008001001240048040000000 120 (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) [] hp0Cert_m28_120 = true := by rfl

def treeCert_m28 : List (List (List CertTree)) := [hp0Cert_m28_30,hp0Cert_m28_39,hp0Cert_m28_42,hp0Cert_m28_54,hp0Cert_m28_57,hp0Cert_m28_60,hp0Cert_m28_72,hp0Cert_m28_87,hp0Cert_m28_99,hp0Cert_m28_102,hp0Cert_m28_105,hp0Cert_m28_120]

theorem checkTree_m28 : checkForSCert (-28) (inExtraK0 (-28)) (inExtra (-28)) (inLoss (-28)) treeCert_m28 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-28 : Int))) = 0x1000248008001001240048040000000 := by rfl
  have hA : (Nat.land 0x1000248008001001240048040000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1000248008001001240048040000000 = [30,39,42,54,57,60,72,87,99,102,105,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m28
  refine checkForSCertLoop_cons checkHp0_m28_30 ?_
  refine checkForSCertLoop_cons checkHp0_m28_39 ?_
  refine checkForSCertLoop_cons checkHp0_m28_42 ?_
  refine checkForSCertLoop_cons checkHp0_m28_54 ?_
  refine checkForSCertLoop_cons checkHp0_m28_57 ?_
  refine checkForSCertLoop_cons checkHp0_m28_60 ?_
  refine checkForSCertLoop_cons checkHp0_m28_72 ?_
  refine checkForSCertLoop_cons checkHp0_m28_87 ?_
  refine checkForSCertLoop_cons checkHp0_m28_99 ?_
  refine checkForSCertLoop_cons checkHp0_m28_102 ?_
  refine checkForSCertLoop_cons checkHp0_m28_105 ?_
  refine checkForSCertLoop_cons checkHp0_m28_120 ?_
  rfl

end Gk04
