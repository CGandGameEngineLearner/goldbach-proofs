import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m3_29_42 : List CertTree :=
[(P 0x6e6d6a6766646361)]

theorem checkHp1_m3_29_42 : checkKAll (-3) (68) 29 42 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 42)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_42 = true := by rfl

def hp1Cert_m3_29_47 : List CertTree :=
[(P 0x6561605f5955)]

theorem checkHp1_m3_29_47 : checkKAll (-3) (73) 29 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 47)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_47 = true := by rfl

def hp1Cert_m3_29_50 : List CertTree :=
[(P 0x615e5d5c5b55),(X 0x6f6a67655f5d5c56555452 LeafCert.inExtraK0)]

theorem checkHp1_m3_29_50 : checkKAll (-3) (76) 29 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 50)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_50 = true := by rfl

def hp1Cert_m3_29_54 : List CertTree :=
[(P 0x6f6a),(P 0x65),(P 0x716a686663615f5a)]

theorem checkHp1_m3_29_54 : checkKAll (-3) (80) 29 54 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 54)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 54)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 54)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_54 = true := by rfl

def hp1Cert_m3_29_57 : List CertTree :=
[(B 0x75726f6c6b66615e57 42 D D),(P 0x736f6d676463615a),(P 0x5d5b54524e),(B 0x6d8f88756e6c66635755524e4c4b 42 D D)]

theorem checkHp1_m3_29_57 : checkKAll (-3) (83) 29 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 57)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_57 = true := by rfl

def hp1Cert_m3_29_60 : List CertTree :=
[(P 0x988e7774706c6b695b514e4b49),(P 0x6561605f5b),(P 0x77736f6d6c61605f5b),(P 0x847e7775706964605d5c554e),(B 0x7775706c6b69514e4b49 42 (P 0x5e5b5a59) (P 0x678b8a7e73726f))]

theorem checkHp1_m3_29_60 : checkKAll (-3) (86) 29 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 60)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_60 = true := by rfl

def hp1Cert_m3_29_74 : List CertTree :=
[(B 0x4443403d3c 50 (P 0x4c4946) (B 0x6462605d58575652514c49 54 (P 0x4e4d) (P 0x6d5b4d))),(P 0x625c5b534b4443)]

theorem checkHp1_m3_29_74 : checkKAll (-3) (100) 29 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 74)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 74)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_74 = true := by rfl

def hp1Cert_m3_29_77 : List CertTree :=
[(B 0x666357434241 47 (P 0x4f4c49) (B 0x5e5b4a49 42 (P 0x6144) (B 0x5a 60 (P 0x6148) D))),(B 0x625f5a4c4b 57 (P 0x6f6e6c64605951) (B 0x745e5951 50 (B 0x58524f 54 D (B 0 60 (P 0x4e) (X 0 LeafCert.inExtraK0))) (P 0x7570645852))),(P 0x625f)]

theorem checkHp1_m3_29_77 : checkKAll (-3) (103) 29 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 77)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_77 = true := by rfl

def hp1Cert_m3_29_80 : List CertTree :=
[(B 0x6d6362615e5c574f4c4743423e3d3c 47 D (P 0x55)),(B 0x92736c5f5c5b5a4c 35 D (P 0x615e5852)),(B 0x6f6c695f5d5c 35 (B 0x58575652 50 D (B 0 54 (K 0) (P 0x50))) (P 0x5652)),(B 0x625b5a4742403e3d3c 50 (P 0x55524c49) (P 0x706b5f55524c))]

theorem checkHp1_m3_29_80 : checkKAll (-3) (106) 29 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 80)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_80 = true := by rfl

def hp1Cert_m3_29_84 : List CertTree :=
[(B 0x3d393633 57 (P 0x6c686057544f4c4b4542) (B 0x5d4b 50 (P 0x61605e5a574f4c3f3c) (B 0x6651 74 (P 0x6d6b60524c3a34) (B 0x57524c463a34 54 (P 0x746f6e8e85716460) (B 0xac7561 47 (P 0x5e5a584f) (B 0x8f726a4f3c 42 (P 0x5450) (P 0x6d))))))),(P 0x44403d3a),(B 0x75726f6c5a573d 57 (P 0x62605e585552514e4b4846) (P 0x8f89706d675e58554e4645)),(P 0x605d5a5549),(P 0x6c6a6765615c5a585754524b49484645),(P 0x605e58575452514e4c4b494846),(P 0x665d5b58575452),(B 0x5a573d3a36 42 (P 0x5d414037) (B 0x5437 57 (P 0x595651504d4b43) (B 0x5daaa49d746c 54 (B 0x9e9a975f5c4d48 50 D (B 0x6a 47 (P 0x3c) (B 0 60 (P 0x42) (X 0 LeafCert.inExtraK0)))) (P 0x61604d4843)))),(P 0x605f5b5a413d3c),(B 0x5a54473c3a 35 (P 0x39) (B 0x57 47 (P 0x73726c665b494845) (B 0x4945 42 (P 0x40) (B 0x5d58 57 (P 0x4e4b) (B 0x6d93746c 50 (P 0x6e615548) (P 0x6e67665548))))))]

theorem checkHp1_m3_29_84 : checkKAll (-3) (110) 29 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 84)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_84 = true := by rfl

def hp1Cert_m3_29_95 : List CertTree :=
[(B 0x392f2b28 60 (P 0x6f695c52504f4db14b4644) (B 0x42 42 (P 0x5a595352504f4d322e2c) (B 0 84 (P 0x5ca29e9d605756545350413d33302a) D))),(P 0x5a5956),(P 0x736c625e5b5853504d4c494643423c),(B 0xb29e9d735b585553504d4c494643423c 60 (P 0x4441) D),(P 0x83726b4cada775625f5a514e494643413c),(P 0x6a5b58555352504f4d4c494643423c),(B 0x73706e625e5b5a5853504f4d494643423c 50 (P 0x3d) (P 0x55)),(B 0x5f5350463c332f 60 (P 0x5c5b5855514d3b) D),(B 0x33302f2b 42 (P 0x5a57545352352c) (B 0x54 54 (P 0x746c6662aaa7a49e9c9a999775725f46434138) (P 0x72605f575653504d434138)))]

theorem checkHp1_m3_29_95 : checkKAll (-3) (121) 29 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 95)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_95 = true := by rfl

def hp1Cert_m3_29_99 : List CertTree :=
[(B 0x5d5a4b484645 84 (P 0x58574c) (B 0x52a66051 77 (P 0x6258) (P 0x6758))),(P 0x5a595652),(P 0x5a5852514f4c4b4948),(B 0x7566605752514f4c4b 57 (P 0x59) (P 0x67)),(B 0xa38f6f6c5d5a57514b4845 50 (P 0x654946) (P 0x666349)),(P 0x635d5c5a504d4b49)]

theorem checkHp1_m3_29_99 : checkKAll (-3) (125) 29 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 99)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_99 = true := by rfl

def hp1Cert_m3_29_110 : List CertTree :=
[(B 0x5a4d4b43413e 50 (P 0x5b524f4948) (B 0x52 77 (P 0xa3736d58) (B 0xa9a66d 47 (P 0x675e58) (P 0x5e4f)))),(B 0xa99f5a4b4442413e3c3734332a 54 (P 0x35) (P 0x755f56)),(B 0x6458554d4b46444342413e3c37343332 74 (P 0x403d) (P 0x7f736152)),(P 0x524d),(P 0x4f4d4c4b464442413e3d3c),(B 0x554d4b46444342413e3c373332 50 (P 0x312e) (B 0 77 (P 0x52493a) (B 0x67 47 (P 0x6d645e2e) (P 0x7364523d2e)))),(P 0x5c5a524d4b4843)]

theorem checkHp1_m3_29_110 : checkKAll (-3) (136) 29 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 110)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_110 = true := by rfl

def hp1Cert_m3_29_119 : List CertTree :=
[(B 0x4b44 110 (B 0x46 47 (P 0x55524f) (B 0xa34f 42 (P 0x504a) (B 0 50 (B 0 77 (P 0x67) (P 0x886d)) (P 0x5852)))) (P 0x58a64c46)),(P 0x4b),(B 0x4a4643423c3b38 77 (P 0x4c49) (B 0xa65e4f 57 (P 0x5041) (P 0x976d))),(P 0x514a4946),(B 0x615b514a49464342 77 (P 0x4f) (P 0x6755)),(B 0x4b444342 47 (P 0x6158524f49) (B 0x554f46 50 D (P 0x5849)))]

theorem checkHp1_m3_29_119 : checkKAll (-3) (145) 29 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 119)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_119 = true := by rfl

def hp1Cert_m3_29_120 : List CertTree :=
[(B 0x5a4b483d3c2b2a28 47 (P 0xa09d5d544e) (B 0xac634e 110 (P 0x58514946) (P 0x524f4c))),(P 0x4b),(B 0x5d5a57544e4b48464543423c 99 (P 0x4c49) (B 0x6349 74 (P 0x61) (P 0x6a))),(B 0xa6574b4846423d3c3a37 80 (P 0x9f725251) (B 0x9e726652 57 (P 0x3b) (P 0x655e))),(P 0x746e655f),(B 0xa7574b46 50 (P 0x51) (P 0x51)),(B 0xa6574b4846423d3c3a37 77 (P 0x51ac726c4a) (P 0x759e89726c)),(B 0x4d4b464342413e 60 (P 0x7e77685c) (B 0x9d6b5c 42 (P 0x49) (B 0x53 57 (P 0x74) (P 0x62)))),(B 0x4b443c3b383735 60 (P 0x9e8d7e7768) (B 0 74 (P 0x6158ada19e6f69) (B 0 47 (B 0x5d52a7544e45 35 (P 0x4342) (P 0x5742)) (B 0x4e 110 (P 0x60555346) (B 0x533d 42 (P 0x4c4a4840) (B 0xa3624a 35 (P 0x5e4342) (P 0x574342)))))))]

theorem checkHp1_m3_29_120 : checkKAll (-3) (146) 29 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 29 120)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_29_120 = true := by rfl

def hp0Cert_m3_29 : List (List CertTree) := [hp1Cert_m3_29_42,hp1Cert_m3_29_47,hp1Cert_m3_29_50,hp1Cert_m3_29_54,hp1Cert_m3_29_57,hp1Cert_m3_29_60,hp1Cert_m3_29_74,hp1Cert_m3_29_77,hp1Cert_m3_29_80,hp1Cert_m3_29_84,hp1Cert_m3_29_95,hp1Cert_m3_29_99,hp1Cert_m3_29_110,hp1Cert_m3_29_119,hp1Cert_m3_29_120]

theorem checkHp0_m3_29 : checkHp0Cert (-3) 0x1804008801124001244840921024020 29 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [32,35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_29 = true := by
  unfold hp0Cert_m3_29
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_29_120 ?_
  rfl

def hp1Cert_m3_32_42 : List CertTree :=
[]

theorem checkHp1_m3_32_42 : checkKAll (-3) (71) 32 42 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 42)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 42)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 42)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_42 = true := by rfl

def hp1Cert_m3_32_47 : List CertTree :=
[(P 0x656463595855)]

theorem checkHp1_m3_32_47 : checkKAll (-3) (76) 32 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 47)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 47)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_47 = true := by rfl

def hp1Cert_m3_32_50 : List CertTree :=
[(P 0x5f5655)]

theorem checkHp1_m3_32_50 : checkKAll (-3) (79) 32 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 50)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 50)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_50 = true := by rfl

def hp1Cert_m3_32_54 : List CertTree :=
[(P 0x695a5958555451),(P 0x6c6b6a66636261554e),(P 0x655c5b575554524e4c)]

theorem checkHp1_m3_32_54 : checkKAll (-3) (83) 32 54 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 54)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 54)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 54)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_54 = true := by rfl

def hp1Cert_m3_32_57 : List CertTree :=
[(P 0x5958555451),(P 0x6c605e5c5b5a57514e)]

theorem checkHp1_m3_32_57 : checkKAll (-3) (86) 32 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 57)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 57)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_57 = true := by rfl

def hp1Cert_m3_32_60 : List CertTree :=
[(P 0x514f4b),(K 0x77716d6a686463605d575554524f),(P 0x514f4e4c4b),(B 0x89807775706c6b6255524b4846 42 (P 0x5953) (P 0x4f))]

theorem checkHp1_m3_32_60 : checkKAll (-3) (89) 32 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 60)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_60 = true := by rfl

def hp1Cert_m3_32_74 : List CertTree :=
[(B 0x685e544d4a4645 57 (P 0x4b) (P 0x5a53)),(P 0x5c5755)]

theorem checkHp1_m3_32_74 : checkKAll (-3) (103) 32 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 74)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 74)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_74 = true := by rfl

def hp1Cert_m3_32_77 : List CertTree :=
[(B 0x65635e5b59544f4a4544 50 (P 0x4946) (P 0x6e6d60)),(B 0x746d6c5e5b544f4a49 60 (P 0x5748) D),(P 0x62)]

theorem checkHp1_m3_32_77 : checkKAll (-3) (106) 32 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 77)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_77 = true := by rfl

def hp1Cert_m3_32_80 : List CertTree :=
[(P 0x60),(B 0x6c5f5d5c504f494643403e 60 (B 0x85776f686360473f 54 (P 0x41) (K 0x45)) D),(P 0x58554f),(B 0x6a649f777069605f5c58564f4e4c4b474340 54 (P 0x41) (K 0x45)),(B 0x68626155474543 42 (P 0x605f44) (B 0x5f5e 60 (P 0x695c4e) D))]

theorem checkHp1_m3_32_80 : checkKAll (-3) (109) 32 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 80)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_80 = true := by rfl

def hp1Cert_m3_32_84 : List CertTree :=
[(P 0x534f4c4a49464443),(P 0x726f98946d6663605e544f4e4c),(B 0x75615c 57 (P 0x5a55544f4e4c) (B 0x5ba66f6e6d675d55514f 42 (B 0x58 54 D (B 0 60 (K 0) (P 0x4e))) (P 0x58))),(P 0x807e75726d6766625d5551504f),(P 0x68675a585755545351),(P 0x6f6d6c686357555452514f),(B 0x685e49464443 57 (P 0x5a595755544c) (B 0x669b997462 50 (P 0x6160514e) (P 0x69616051))),(B 0x544f4c48 47 (P 0x6d6c6663605e4e) (P 0x756463604e)),(B 0x575547433f3e 57 (P 0x5c5b5351504e) (B 0x6ba093745f51 50 (P 0x6f6e6d5e5d5b48) (P 0x6648)))]

theorem checkHp1_m3_32_84 : checkKAll (-3) (113) 32 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 84)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_84 = true := by rfl

def hp1Cert_m3_32_95 : List CertTree :=
[(B 0x5e5d5653 57 D (P 0x74)),(B 0x5853504f4d4c4946453f 60 (P 0x47) D),(B 0x755f5c544f4c494645 60 (P 0x47) D),(B 0x534d46403f3d36 60 (P 0x4745443b38) D),(P 0x615d585553504f4d4c494645403f),(B 0x75574d49463f38 57 (P 0x5c554441) (P 0x5c5551))]

theorem checkHp1_m3_32_95 : checkKAll (-3) (124) 32 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 95)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_95 = true := by rfl

def hp1Cert_m3_32_99 : List CertTree :=
[(B 0xa05945424039352d 57 (B 0x66635e5a575654535048 74 (B 0x69654d44 47 (P 0x49) (B 0 50 (P 0x33) (B 0 80 D (B 0 84 (K 0) (P 0x30))))) (P 0x4b4944)) (P 0x5d5a)),(B 0x6c6663544f4c45403f39 80 (P 0x433e34) (B 0x5b5134 54 (P 0x7573716b5f5d504d) (B 0x755d 77 (P 0x413d37) (B 0x9a735f58 60 (B 0x723d 74 (P 0x3a) (X 0 LeafCert.inExtraK0)) (P 0x483d))))),(P 0x6e615e5754514f4e4c49464542403f),(P 0x4d454241403f39),(P 0x4b4846454442403f3d),(B 0x7068656160514f494847464542403f 47 (P 0x4c) (B 0x55 54 (P 0x534e) (X 0x4e LeafCert.inExtraK0))),(P 0x4b46454442403f),(P 0x746560514f4e454241403f39),(P 0x474542403f3e39),(B 0x6663544f4542403f39 80 (P 0x473e34) (B 0x34 50 (P 0x5c5b514e4c463d33) (B 0xa36051 60 (P 0x47463d) (B 0x90726e6d6b5e5b5748 54 (P 0x5d) (P 0x55))))),(P 0x635d5c5551504e4d4c)]

theorem checkHp1_m3_32_99 : checkKAll (-3) (128) 32 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 99)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_99 = true := by rfl

def hp1Cert_m3_32_110 : List CertTree :=
[(B 0x54a0995d524e44 57 D (P 0x74)),(B 0x6d5e544f4e4c 74 (P 0x58) (P 0x5b)),(P 0x54504f4e),(P 0x5c55514f4e4d46)]

theorem checkHp1_m3_32_110 : checkKAll (-3) (139) 32 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 110)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_110 = true := by rfl

def hp1Cert_m3_32_119 : List CertTree :=
[]

theorem checkHp1_m3_32_119 : checkKAll (-3) (148) 32 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 119)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 119)) (peelOutside (148) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_119 = true := by rfl

def hp1Cert_m3_32_120 : List CertTree :=
[(B 0x54534b48454441403a 47 D (P 0x604e3c)),(P 0x605d514e4b4846454342403f3c3a),(B 0x60544e4b4845403f3c 99 (P 0x88724f423d) (B 0x7242 84 (P 0x9275615e4c) (B 0x6e514c 77 (P 0x5a) (P 0x73)))),(P 0x544e4b4845),(P 0x5f4b4948),(P 0x4e4b),(P 0x4d),(P 0x54514e4b48),(P 0x6a674e4b48),(B 0x6360544e4b484542403f3d3c3a 80 (P 0x5d4f) (B 0x7566554f 74 (P 0x77) (P 0x49))),(B 0x544c4b48454441403a 47 D (B 0x4e3c 60 (P 0x6553) (P 0x6053)))]

theorem checkHp1_m3_32_120 : checkKAll (-3) (149) 32 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 32 120)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 120)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_32_120 = true := by rfl

def hp0Cert_m3_32 : List (List CertTree) := [hp1Cert_m3_32_42,hp1Cert_m3_32_47,hp1Cert_m3_32_50,hp1Cert_m3_32_54,hp1Cert_m3_32_57,hp1Cert_m3_32_60,hp1Cert_m3_32_74,hp1Cert_m3_32_77,hp1Cert_m3_32_80,hp1Cert_m3_32_84,hp1Cert_m3_32_95,hp1Cert_m3_32_99,hp1Cert_m3_32_110,hp1Cert_m3_32_119,hp1Cert_m3_32_120]

theorem checkHp0_m3_32 : checkHp0Cert (-3) 0x1804008801124001244840921024020 32 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [35,42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_32 = true := by
  unfold hp0Cert_m3_32
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_32_120 ?_
  rfl

def hp1Cert_m3_35_42 : List CertTree :=
[]

theorem checkHp1_m3_35_42 : checkKAll (-3) (74) 35 42 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 42)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_42 = true := by rfl

def hp1Cert_m3_35_47 : List CertTree :=
[(P 0x5352)]

theorem checkHp1_m3_35_47 : checkKAll (-3) (79) 35 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 47)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 47)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_47 = true := by rfl

def hp1Cert_m3_35_50 : List CertTree :=
[]

theorem checkHp1_m3_35_50 : checkKAll (-3) (82) 35 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 50)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_50 = true := by rfl

def hp1Cert_m3_35_54 : List CertTree :=
[(P 0x6c6a6461605f5e5d56545251),(P 0x5b575552514e)]

theorem checkHp1_m3_35_54 : checkKAll (-3) (86) 35 54 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 54)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 54)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 54)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_54 = true := by rfl

def hp1Cert_m3_35_57 : List CertTree :=
[(P 0x5f5e5a504f4b)]

theorem checkHp1_m3_35_57 : checkKAll (-3) (89) 35 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 57)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_57 = true := by rfl

def hp1Cert_m3_35_60 : List CertTree :=
[(P 0x655651504b),(P 0x6f68676664635f5e5b5a58575452514f),(P 0x6b6966646361605e5c5b5a58514f4e),(B 0x8884718a8785837c7b777572706f624b 47 (P 0x615b514e4c) (P 0x554e))]

theorem checkHp1_m3_35_60 : checkKAll (-3) (92) 35 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 60)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_60 = true := by rfl

def hp1Cert_m3_35_74 : List CertTree :=
[(B 0x684d48 54 (P 0x7773726e6b69655b535150) (P 0x6b5150)),(B 0x887772706f686663615e554d4c 60 (P 0x4b) D),(P 0x71706f6c63625e5b5a53514c4b)]

theorem checkHp1_m3_35_74 : checkKAll (-3) (106) 35 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 74)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_74 = true := by rfl

def hp1Cert_m3_35_77 : List CertTree :=
[(B 0x655b594a48444342 54 (P 0x4d) (P 0x6d6b6a6051)),(P 0x6d6563625f5e5b5855524c4a4846433d),(B 0xa6738b8874726d666563615e574c4a484643 60 (P 0x3f) D)]

theorem checkHp1_m3_35_77 : checkKAll (-3) (109) 35 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 77)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_77 = true := by rfl

def hp1Cert_m3_35_80 : List CertTree :=
[(P 0x6360),(B 0x52b16c66635f4c46433d39 60 (P 0x7468675e585751504e4742) D),(B 0x748b75726662605f4f4946433d 54 (P 0x56554542413e) (P 0x6797706f6a5552483e)),(P 0x45434241),(P 0x6f6c665f5e5c5b5857555251504f4e48474643),(B 0x6243403e3937 60 (P 0xa2997770695c534742) (B 0x8c84705c58514742 42 (P 0x35) D))]

theorem checkHp1_m3_35_80 : checkKAll (-3) (112) 35 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 80)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_80 = true := by rfl

def hp1Cert_m3_35_84 : List CertTree :=
[(P 0x896e5f504f4a),(B 0x64976c666360575251 60 (P 0x5c) (P 0x685b)),(B 0x75634f4c42 60 (P 0x6462605e5b5a5748) (B 0x9d70665b57 54 (P 0x5655) (P 0x64615c))),(P 0x4e4d4c),(P 0x5d59),(P 0x6b696665605c5b5a5754),(B 0x5444423d 54 (P 0x74726b5f5e564d) (P 0x866d6663988e776b685e564d43)),(B 0x91655754524c4a 57 (B 0x746e6c5f 47 D (P 0x5d)) (P 0x746e6c5f)),(P 0x5f5c)]

theorem checkHp1_m3_35_84 : checkKAll (-3) (116) 35 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 84)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_84 = true := by rfl

def hp1Cert_m3_35_95 : List CertTree :=
[(B 0x535251 47 (P 0x605c5855) (P 0x636055)),(B 0x6c63574f4d4843423938 60 (P 0x644441) D),(B 0x756650434239 60 (P 0x7f74716967625e5a555251484441) D),(P 0x74725f5c555453514f494643424139),(P 0x4f4d4c4a464342413d39),(P 0x706b97948e7567625f5553504f4d474643423937),(B 0x54535042413936 54 (B 0x755f5638 47 (P 0x31) (P 0x4e)) (P 0x5c564d38))]

theorem checkHp1_m3_35_95 : checkKAll (-3) (127) 35 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 95)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_95 = true := by rfl

def hp1Cert_m3_35_99 : List CertTree :=
[(B 0x594a484534322e 80 (P 0x625f5c564c3e) (B 0 54 (P 0x5b5651504c4337) (B 0x37 77 (B 0x654f4c4441 47 (P 0x6967645e545130) (B 0x30 57 (B 0x745e5d5750 50 (P 0x605c) (B 0x49 84 (X 0 (LeafCert.neither [44,14] [(51,[(-55,-1)])] [44,14] [[(44,1),(51,1),(65,1),(66,1),(72,1),(87,1)],[(14,1),(21,1),(29,-1),(51,-1),(80,-1),(87,-1),(95,1),(117,1)]] 0x8001060008100000000000 1 [])) (P 0x5133))) (P 0x726e6c5f504e))) (P 0x746e65a3a09c99906b5041)))),(B 0x54483c34 84 (B 0x635e5d5b58575552514f3f33 54 D (B 0 60 (P 0x65) (B 0 74 (P 0x56) (P 0x64)))) (B 0x756f6c6663605b4c4233 54 (P 0x706b655f) (B 0x5e5d 80 (P 0x3e37) (B 0x7258555137 60 (B 0x71 74 (X 0 LeafCert.inExtraK0) (P 0x3d)) (P 0x57))))),(B 0x7563574f4843423f34 57 (P 0x50a6a39e7268605e5d) (B 0x5d 77 (P 0x584e4c4941) (B 0x91726e6d66493a 60 (P 0x5a5653) (B 0 74 (P 0x4b443d) (B 0x3d 54 (B 0x60 80 (P 0x46) (P 0x37)) (B 0x736460 80 (P 0x3e) (P 0x5c))))))),(P 0x5655504f4845),(P 0x4e484645434241),(B 0x7e77706f696563625e56524f4b48454442 50 (P 0x67) (P 0x58)),(B 0x7e77706f696563625e564f4b48454442 50 (P 0x67) (P 0x58)),(P 0x4e484645434241),(B 0x9e94645f5d55504f4845 50 (P 0x61) (P 0x52)),(B 0x7563574f4845433f34 74 (P 0x9993726e66615e4c49) (B 0x724c 60 (P 0x5b524b443d) (B 0x523d 57 (P 0x5e5d50) (B 0 77 (P 0x584e41) (B 0x6b66493a 80 (P 0x6d6046) (B 0 54 (P 0x5537) (P 0x6d6055))))))),(P 0x63605c555251504d38)]

theorem checkHp1_m3_35_99 : checkKAll (-3) (131) 35 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 99)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_99 = true := by rfl

def hp1Cert_m3_35_110 : List CertTree :=
[(B 0x59444342 47 (P 0x6c585554514d4946) (B 0xa060555146 60 (P 0x6c53) (P 0x6353))),(P 0x5855514f4d),(P 0x5751504f),(B 0x98776f68655351484241 50 (B 0x615b 80 (P 0x43) (P 0x5c)) (P 0x4d)),(B 0x5148454442413d3a3732 57 (P 0x534f4d3b) (B 0x6053 84 (B 0x74 54 (P 0x38) (P 0x56)) (P 0x936663a29274)))]

theorem checkHp1_m3_35_110 : checkKAll (-3) (142) 35 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 110)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_110 = true := by rfl

def hp1Cert_m3_35_119 : List CertTree :=
[(B 0x4a48433b3938 110 (P 0x515046) (B 0 50 (P 0x75535250b2a34f3a) (B 0x524c3d 54 (P 0x5f595350) (B 0x5041 60 (P 0x5856534744) (B 0x6556 84 (B 0x51 47 D (B 0 74 (P 0x7769) (B 0 77 (P 0x5f) (B 0 80 (P 0x55) (B 0 95 (P 0x46) (B 0 57 (B 0x5944 99 (X 0 LeafCert.inExtraK0) (P 0x42)) (B 0x5944 99 (P 0x42) (X 0 LeafCert.inExtraK0)))))))) (P 0x66595751)))))),(P 0x524f4c4a),(P 0xa3916d5957524f4a494843),(P 0x57534c4a4948),(B 0x72635d574c4a494843 57 (B 0x44 74 (P 0x69) (B 0 77 (P 0x6c) (B 0 80 (P 0x55) (B 0 84 (P 0x51) (B 0 95 (P 0x46) (X 0 LeafCert.inExtraK0)))))) (P 0x5944)),(B 0 47 (P 0x615552) (P 0x4f))]

theorem checkHp1_m3_35_119 : checkKAll (-3) (151) 35 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 119)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_119 = true := by rfl

def hp1Cert_m3_35_120 : List CertTree :=
[(B 0x594b4a48423d39 47 (P 0x51504e) (P 0x5f9f634e3c)),(B 0x9e60524c4b 57 D (P 0x58)),(P 0x6a65645655514d4c4b48),(P 0x58),(P 0x514c4b),(P 0x514c4b),(B 0x4c4b4844423d 47 (P 0x6453524d) (B 0x514e3c 50 D (P 0x6052))),(B 0x4b4844 47 (P 0x645d54514e) (B 0x4e 42 (P 0x5f504f4a) (B 0xa6534a 57 (P 0x6e) (P 0x58))))]

theorem checkHp1_m3_35_120 : checkKAll (-3) (152) 35 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 35 120)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_35_120 = true := by rfl

def hp0Cert_m3_35 : List (List CertTree) := [hp1Cert_m3_35_42,hp1Cert_m3_35_47,hp1Cert_m3_35_50,hp1Cert_m3_35_54,hp1Cert_m3_35_57,hp1Cert_m3_35_60,hp1Cert_m3_35_74,hp1Cert_m3_35_77,hp1Cert_m3_35_80,hp1Cert_m3_35_84,hp1Cert_m3_35_95,hp1Cert_m3_35_99,hp1Cert_m3_35_110,hp1Cert_m3_35_119,hp1Cert_m3_35_120]

theorem checkHp0_m3_35 : checkHp0Cert (-3) 0x1804008801124001244840921024020 35 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [42,47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_35 = true := by
  unfold hp0Cert_m3_35
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_35_120 ?_
  rfl

def hp1Cert_m3_42_47 : List CertTree :=
[]

theorem checkHp1_m3_42_47 : checkKAll (-3) (86) 42 47 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 47)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_47 = true := by rfl

def hp1Cert_m3_42_50 : List CertTree :=
[]

theorem checkHp1_m3_42_50 : checkKAll (-3) (89) 42 50 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 50)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_50 = true := by rfl

def hp1Cert_m3_42_54 : List CertTree :=
[(P 0x696766656361605f5e)]

theorem checkHp1_m3_42_54 : checkKAll (-3) (93) 42 54 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 54)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (peelOutside (93) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_54 = true := by rfl

def hp1Cert_m3_42_57 : List CertTree :=
[(P 0x6865),(P 0x66)]

theorem checkHp1_m3_42_57 : checkKAll (-3) (96) 42 57 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_57 = true := by rfl

def hp1Cert_m3_42_74 : List CertTree :=
[(P 0x6a6968615e544f4e4d4c4a),(P 0x837f7b7775726d685e5b57514f4d),(P 0x635f5e5c5b58555453504f4d),(P 0x605f5a555150),(P 0x5653)]

theorem checkHp1_m3_42_74 : checkKAll (-3) (113) 42 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 74)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 74)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_74 = true := by rfl

def hp1Cert_m3_42_77 : List CertTree :=
[(B 0x736e6764625f9a926c69544e4c4a49 57 (X 0x59 LeafCert.inExtraK0) (P 0x6859)),(B 0x8275726657514f4c4a 54 (P 0x4d) (P 0x646160)),(P 0x6665645f5e),(P 0x686765635f5d5b59554b4a49),(P 0x5c)]

theorem checkHp1_m3_42_77 : checkKAll (-3) (116) 42 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 77)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_77 = true := by rfl

def hp1Cert_m3_42_80 : List CertTree :=
[(P 0x6f),(P 0x6563625f5e595856514f4c4a474645444341403e3a),(P 0x605f5e5c5b594e4c4a49474241403e),(P 0x5d5c4b4a),(B 0x65625f5c 54 (P 0x64635e5855) (P 0x6b696455))]

theorem checkHp1_m3_42_80 : checkKAll (-3) (119) 42 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 80)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_80 = true := by rfl

def hp1Cert_m3_42_84 : List CertTree :=
[(P 0x65),(B 0x65 50 (P 0x6f60) (P 0x6660))]

theorem checkHp1_m3_42_84 : checkKAll (-3) (123) 42 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 84)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (peelOutside (123) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_84 = true := by rfl

def hp1Cert_m3_42_95 : List CertTree :=
[(P 0x6f5e5d595856),(P 0x6f6059),(P 0x726b5f5c59565453504a4338),(P 0x625f5d5c5956555351504d4a46),(P 0x5f5c5a5958565553504f4e4d4a46),(P 0x575553504f4d4b4a49),(P 0x5f5c5a59585553504f4e4d4c4a4640),(P 0x625f5d5c595856555351504d4a46),(P 0x665e)]

theorem checkHp1_m3_42_95 : checkKAll (-3) (134) 42 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 95)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_95 = true := by rfl

def hp1Cert_m3_42_99 : List CertTree :=
[(B 0x635e59544f4c4a483c393635343332 74 (P 0x4b494441) (P 0x69564944)),(B 0x6359574f4a3f39363534 74 (P 0x625f4b494441) (B 0x564c44 77 (P 0x6c5f4e4941) (P 0x83757466655f504941))),(P 0x434239),(P 0x5e59),(P 0x4b4a494845),(P 0x4e4c4a4948454442),(P 0x5e59),(P 0x635c5956)]

theorem checkHp1_m3_42_99 : checkKAll (-3) (138) 42 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 99)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (peelOutside (138) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_99 = true := by rfl

def hp1Cert_m3_42_110 : List CertTree :=
[(B 0x544e464441403e3730 77 (P 0x6865645d524a49) (P 0x6f68996c5d594a)),(B 0x58a2605552514a 74 (P 0x64) (P 0x6f)),(P 0x635f5c52504d4a44434140),(P 0x6f6765625f5c565352504d4a464441403e3d),(B 0x9c6aa36e5c5652504d4a464441403e 74 (P 0x5857) (P 0x6965)),(P 0x6964615b574f4d4c4b4a),(P 0x615a58524f4e4d),(P 0x56514d4c4a),(B 0x6e625f5c565352504d4a464441403e 77 (P 0x554c) (P 0x837167)),(P 0x936663585755524f)]

theorem checkHp1_m3_42_110 : checkKAll (-3) (149) 42 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 110)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 110)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_110 = true := by rfl

def hp1Cert_m3_42_119 : List CertTree :=
[(B 0xa055544e4c4a 57 (P 0x6859) (P 0x5d59)),(B 0x574f4c4a4340 54 (B 0x525150 99 (P 0x6c) (P 0x58)) (P 0x75665041)),(P 0x52),(B 0x966853504f4c4a 99 (B 0x5e49 74 (P 0x55) (B 0 77 (B 0 84 (B 0 95 (P 0x4d) (K 0)) (P 0x58)) (P 0x6c))) (P 0x6d5e49)),(P 0x59504f4c4a)]

theorem checkHp1_m3_42_119 : checkKAll (-3) (158) 42 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 119)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 119)) (peelOutside (158) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_119 = true := by rfl

def hp1Cert_m3_42_120 : List CertTree :=
[(B 0x4f4e4b4a48444240 80 (P 0x5f5d) (P 0x6f5e5d)),(P 0x58),(P 0x58514f4e4b4a),(P 0x51),(P 0x60514f4e4b4a484442),(B 0x504b 47 (P 0x574f4e) (P 0x574f4e))]

theorem checkHp1_m3_42_120 : checkKAll (-3) (159) 42 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 42 120)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (peelOutside (159) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_42_120 = true := by rfl

def hp0Cert_m3_42 : List (List CertTree) := [hp1Cert_m3_42_47,hp1Cert_m3_42_50,hp1Cert_m3_42_54,hp1Cert_m3_42_57,hp1Cert_m3_42_74,hp1Cert_m3_42_77,hp1Cert_m3_42_80,hp1Cert_m3_42_84,hp1Cert_m3_42_95,hp1Cert_m3_42_99,hp1Cert_m3_42_110,hp1Cert_m3_42_119,hp1Cert_m3_42_120]

theorem checkHp0_m3_42 : checkHp0Cert (-3) 0x1804008801124001244840921024020 42 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [47,50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_42 = true := by
  unfold hp0Cert_m3_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_57 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_42_120 ?_
  rfl

def hp0Cert_m3_47 : List (List CertTree) :=
[[(P 0x706f6b5c5a585755)],[(B 0x6b68636158 60 (P 0x5c) D),(P 0x57)],[(P 0x6c6751504f4e4d4c4a494645),(P 0x57565554)],[(B 0x6c6b63625e5b5451504f4e4d4c494746454341 60 (P 0x56) D),(K 0x716864635f5e5d5c5b565453504f4e4c49),(B 0x9a948e736c6968625f544643403e3d3c37 60 (P 0x5c) D)],[(P 0x676665635e5b5857554e3e3c),(P 0x595857554b494846454443423f3c),(P 0x746d646362605e5b5857554b4946454443423f3c),(P 0x6c6a6765645e5d57534e4c49464543423f3c),(B 0x66625f5e5b58574e 57 (P 0x534c) (P 0x6e6d67))],[(B 0x544e 84 (P 0x75726f615f5e5745) (B 0x8a756c635f45 60 (P 0x47) D)),(B 0x6e686563625f5d544f4e4d4544 74 (P 0x52) (P 0x88736a)),(P 0x5f5e5753504e4d)],[(P 0x3e3c3a39),(P 0x443d3c),(B 0x68635d57544f48 84 (P 0x3f) (B 0x7775726b655b554c 74 (P 0x49) (B 0x56 77 (P 0x46) (B 0 80 (P 0x43) (X 0 LeafCert.inExtraK0))))),(P 0x4b),(P 0x645f5d58575554514f4e4c4948),(P 0x635e5d5b),(P 0x3836)],[(P 0x635f5d5b54524f4e),(P 0x5d5b54),(B 0x67645d55544e4d464544413e 84 (P 0x48) D)],[(P 0x54),(P 0x5554)],[(P 0x635f52504f4e4b4845),(P 0x58504f4e4b4948),(B 0x5b56524f4e4b 74 (P 0x57) (P 0x77)),(P 0x54),(P 0x6c66635251),(B 0x5b58524f4e4b48 77 (P 0x5a) (P 0x74)),(P 0x575251)]]

theorem checkHp0_m3_47 : checkHp0Cert (-3) 0x1804008801124001244840921024020 47 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [50,54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_47 = true := by rfl

def hp1Cert_m3_50_60 : List CertTree :=
[(P 0x6e6d6967666361605f5e5d504e)]

theorem checkHp1_m3_50_60 : checkKAll (-3) (107) 50 60 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 60)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 60)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 60)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_60 = true := by rfl

def hp1Cert_m3_50_74 : List CertTree :=
[(P 0x6e6d6867665f5d58565251504f),(K 0x6a6967666562605c5b5a5857565352514f4d4c494847)]

theorem checkHp1_m3_50_74 : checkKAll (-3) (121) 50 74 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 74)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 74)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 74)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_74 = true := by rfl

def hp1Cert_m3_50_77 : List CertTree :=
[(P 0x545351504f4d4c4a494846),(P 0x6967665a585756)]

theorem checkHp1_m3_50_77 : checkKAll (-3) (124) 50 77 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 77)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 77)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 77)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_77 = true := by rfl

def hp1Cert_m3_50_80 : List CertTree :=
[(P 0x6b676662615e57555451504d4c49484746433f),(P 0x6b67666461605f5e5c575655535251504c4948474644433f),(P 0x6d686664625f5b58575149474643403f3d)]

theorem checkHp1_m3_50_80 : checkKAll (-3) (127) 50 80 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 80)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 80)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 80)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_80 = true := by rfl

def hp1Cert_m3_50_84 : List CertTree :=
[(B 0x896b62615f5e5d585551504845 60 (P 0x706d645c) (P 0x88827464)),(P 0x6c676661605f5e4e4c494846454342413f),(P 0x74726d69676562615e585352514b49484544423f),(P 0x74726d696765625e585752514b49484544423f),(P 0x6c676661605f5e4e4c494846454342413f),(B 0x896d6b62615e5b585551504745 57 (P 0x4f) (P 0x67))]

theorem checkHp1_m3_50_84 : checkKAll (-3) (131) 50 84 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 84)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_84 = true := by rfl

def hp1Cert_m3_50_95 : List CertTree :=
[(B 0x413d3a 77 (P 0x4f4a46) (B 0x6560a79a97906e635e535146 80 (P 0x47) (P 0x5d5c52))),(B 0x68625f5e5b5957514d484644 84 (P 0x45) D),(P 0x5f5e5c565351504d484541)]

theorem checkHp1_m3_50_95 : checkKAll (-3) (142) 50 95 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 95)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 95)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 95)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_95 = true := by rfl

def hp1Cert_m3_50_99 : List CertTree :=
[(P 0x5f5e5d5c),(B 0x91655f5d5b413f3d3b 77 (P 0x6e6c) (P 0x746e)),(P 0x63615e5d5a5752473f3e),(P 0x656463625e58575652514f),(P 0x4e4c4a),(B 0x7266635e5d57524f43 77 (P 0x4e4c) (B 0x906e675849 74 (P 0x4b) (B 0 54 (B 0x6d60 80 (X 0 LeafCert.inExtraK0) (P 0x46)) (B 0x6d60 80 (P 0x46) (P 0x5551))))),(P 0x63605d5c)]

theorem checkHp1_m3_50_99 : checkKAll (-3) (146) 50 99 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 99)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_99 = true := by rfl

def hp1Cert_m3_50_110 : List CertTree :=
[(P 0x605f5c595855),(P 0x5c58)]

theorem checkHp1_m3_50_110 : checkKAll (-3) (157) 50 110 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 110)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (peelOutside (157) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_110 = true := by rfl

def hp1Cert_m3_50_119 : List CertTree :=
[(B 0x59575352504f4c4a4948 84 (P 0x605f) (P 0x665f)),(P 0x5756),(P 0x595352),(P 0x585755)]

theorem checkHp1_m3_50_119 : checkKAll (-3) (166) 50 119 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 119)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (peelOutside (166) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_119 = true := by rfl

def hp1Cert_m3_50_120 : List CertTree :=
[(P 0x504e4d),(P 0x58),(P 0x5753),(P 0x5d57514e),(P 0x57),(P 0x605d57514e4b),(P 0x5753),(B 0x57514e4b4a 57 (P 0x4f4c) (P 0x625e5958))]

theorem checkHp1_m3_50_120 : checkKAll (-3) (167) 50 120 (Nat.land 0x1804008801124001244840921024020 (rangeMask 50 120)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 120)) (peelOutside (167) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 120)) (-3))))) (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) hp1Cert_m3_50_120 = true := by rfl

def hp0Cert_m3_50 : List (List CertTree) := [hp1Cert_m3_50_60,hp1Cert_m3_50_74,hp1Cert_m3_50_77,hp1Cert_m3_50_80,hp1Cert_m3_50_84,hp1Cert_m3_50_95,hp1Cert_m3_50_99,hp1Cert_m3_50_110,hp1Cert_m3_50_119,hp1Cert_m3_50_120]

theorem checkHp0_m3_50 : checkHp0Cert (-3) 0x1804008801124001244840921024020 50 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [54,57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_50 = true := by
  unfold hp0Cert_m3_50
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m3_50_120 ?_
  rfl

def hp0Cert_m3_54 : List (List CertTree) :=
[[],[(P 0x696462615f5e5a565553)],[(P 0x48474643413e)],[(P 0x6b69656462615c5857565552504d4c)],[(P 0x716b676664605f5e5c575655545150),(P 0x6b676665625e57555451)],[(B 0x615aac8d68655f5c564744413e 74 (P 0x6a69) (P 0x7170)),(B 0x65629c9a99725f5c4946 74 (P 0x4d) (P 0x61605b574c))],[(B 0x68655f565352504d43 74 (P 0x64615b554b) (P 0x706961)),(B 0x75716b625f5c5653524d4c 74 D (B 0 77 D (B 0 80 (B 0 84 (P 0x55) D) (P 0x64)))),(P 0x5f5b)],[(P 0x65625c595653504f4d4a),(P 0x625956555352504f4d)],[(P 0x646056555251504e4c4b),(P 0x6056555251504e)]]

theorem checkHp0_m3_54 : checkHp0Cert (-3) 0x1804008801124001244840921024020 54 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [57,60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_54 = true := by rfl

def hp0Cert_m3_57 : List (List CertTree) :=
[[],[],[],[(P 0x6967664b484645),(P 0x6c686766604e4c484645444342)],[(P 0x57514f4d)],[(P 0x63)],[(P 0x67),(P 0x655c5b5958)],[(P 0x59),(P 0x59),(P 0x59)],[]]

theorem checkHp0_m3_57 : checkHp0Cert (-3) 0x1804008801124001244840921024020 57 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [60,74,77,80,84,95,99,110,119,120] hp0Cert_m3_57 = true := by rfl

def hp0Cert_m3_60 : List (List CertTree) :=
[[],[],[(P 0x6964625e5c5b5856555352504f4d4c494746)],[(P 0x696766),(P 0x6c6b6a6766)],[(P 0x51504d)],[(P 0x71706f6c63625e5b),(P 0x6b61605e5d),(P 0x61605e5b55)],[(B 0x8d7e776f6965646053 95 (B 0x61 80 D (B 0 84 (P 0x56) (X 0 LeafCert.inExtraK0))) (P 0x4d)),(P 0x6b6a6766615b5553),(P 0x655c5b585756),(B 0x7165646260534d 77 (P 0x4f) (B 0 84 (P 0x56) (B 0 80 (X 0x7566615c LeafCert.inExtraK0) (X 0x75706b52 LeafCert.inExtraK0)))),(P 0x65635e5553)],[(P 0x626160595653),(P 0x84755d59),(P 0x6c5d59),(P 0x625c5b59585653)],[(P 0x5c58),(B 0x5c5856 74 (P 0x6f57) (P 0x6057)),(P 0x62585756)]]

theorem checkHp0_m3_60 : checkHp0Cert (-3) 0x1804008801124001244840921024020 60 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [74,77,80,84,95,99,110,119,120] hp0Cert_m3_60 = true := by rfl

def hp0Cert_m3_74 : List (List CertTree) :=
[[(P 0x6e6d6a6967665d)],[(P 0x64625c585553),(P 0x54)],[(P 0x62615f5d57555251),(P 0x6b6a69666463)],[(P 0x6564625c58)],[],[(P 0x696664605d),(P 0x59)]]

theorem checkHp0_m3_74 : checkHp0Cert (-3) 0x1804008801124001244840921024020 74 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [77,80,84,95,99,110,119,120] hp0Cert_m3_74 = true := by rfl

def hp0Cert_m3_77 : List (List CertTree) :=
[[],[(P 0x605755)],[],[(P 0x6d6c6463615a)],[],[]]

theorem checkHp0_m3_77 : checkHp0Cert (-3) 0x1804008801124001244840921024020 77 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [80,84,95,99,110,119,120] hp0Cert_m3_77 = true := by rfl

def hp0Cert_m3_80 : List (List CertTree) :=
[[],[],[],[(P 0x6562)],[],[(P 0x66),(P 0x66)]]

theorem checkHp0_m3_80 : checkHp0Cert (-3) 0x1804008801124001244840921024020 80 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [84,95,99,110,119,120] hp0Cert_m3_80 = true := by rfl

def hp0Cert_m3_84 : List (List CertTree) :=
[[],[],[],[]]

theorem checkHp0_m3_84 : checkHp0Cert (-3) 0x1804008801124001244840921024020 84 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [95,99,110,119,120] hp0Cert_m3_84 = true := by rfl

def hp0Cert_m3_95 : List (List CertTree) :=
[[],[],[]]

theorem checkHp0_m3_95 : checkHp0Cert (-3) 0x1804008801124001244840921024020 95 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [99,110,119,120] hp0Cert_m3_95 = true := by rfl

def hp0Cert_m3_99 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m3_99 : checkHp0Cert (-3) 0x1804008801124001244840921024020 99 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [110,119,120] hp0Cert_m3_99 = true := by rfl

def hp0Cert_m3_110 : List (List CertTree) :=
[]

theorem checkHp0_m3_110 : checkHp0Cert (-3) 0x1804008801124001244840921024020 110 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [119,120] hp0Cert_m3_110 = true := by rfl

def hp0Cert_m3_119 : List (List CertTree) :=
[]

theorem checkHp0_m3_119 : checkHp0Cert (-3) 0x1804008801124001244840921024020 119 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [120] hp0Cert_m3_119 = true := by rfl

def hp0Cert_m3_120 : List (List CertTree) :=
[]

theorem checkHp0_m3_120 : checkHp0Cert (-3) 0x1804008801124001244840921024020 120 (inExtraK0 (-3)) (inExtra (-3)) (inLoss (-3)) [] hp0Cert_m3_120 = true := by rfl

def hp1Cert_m1_15_30 : List CertTree :=
[]

theorem checkHp1_m1_15_30 : checkKAll (-1) (44) 15 30 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_30 = true := by rfl

def hp1Cert_m1_15_51 : List CertTree :=
[(P 0x676664)]

theorem checkHp1_m1_15_51 : checkKAll (-1) (65) 15 51 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 51)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_51 = true := by rfl

def hp1Cert_m1_15_60 : List CertTree :=
[(P 0x766f6c67605b585755545251),(B 0x726d6966635b5a58575251 30 D (K 0))]

theorem checkHp1_m1_15_60 : checkKAll (-1) (74) 15 60 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_60 = true := by rfl

def hp1Cert_m1_15_66 : List CertTree :=
[(P 0x63605e),(P 0x63605e),(P 0x63605e5d5b5a58)]

theorem checkHp1_m1_15_66 : checkKAll (-1) (80) 15 66 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_66 = true := by rfl

def hp1Cert_m1_15_72 : List CertTree :=
[(P 0x73706d6764635d5855514e4c46),(P 0x5d5a5854514f4e4c),(P 0xa38d706a5b585552514f46),(B 0x6a9d6d67645e5b58554f4c463d 51 (P 0x5a4b) (P 0x695a4b))]

theorem checkHp1_m1_15_72 : checkKAll (-1) (86) 15 72 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 72)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_72 = true := by rfl

def hp1Cert_m1_15_81 : List CertTree :=
[(B 0x63575554514f4e 51 D (P 0x5b)),(B 0x63575554514f4e 51 D (P 0x72)),(B 0x6c5857514f4e4b48 60 (P 0x5a5552) (P 0x7673645a))]

theorem checkHp1_m1_15_81 : checkKAll (-1) (95) 15 81 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_81 = true := by rfl

def hp1Cert_m1_15_87 : List CertTree :=
[(B 0x67584e4946403f3d3a37 60 (P 0x6c5d555242) (P 0x559d91736d5d42)),(P 0x8a706f6d6c5a58524945),(B 0x584c4945403f3d 30 (P 0x5d5a55514e) (P 0x72706a665d514e)),(B 0x6758554e494645403f3d3a37 60 (P 0x6a645d545242) (P 0x706f6d6c645d5442)),(B 0x6157514c4b4946393733 60 (P 0x6d6c5a) (P 0x706f5b5a))]

theorem checkHp1_m1_15_87 : checkKAll (-1) (101) 15 87 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 87)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_87 = true := by rfl

def hp1Cert_m1_15_96 : List CertTree :=
[(P 0x51),(B 0x55514e4c48403f3d 30 (P 0x4f45) (P 0x4f45)),(P 0x675d57524f4e4c48403d3a3937),(P 0x51),(P 0x616052514c4b4948)]

theorem checkHp1_m1_15_96 : checkKAll (-1) (110) 15 96 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 96)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_96 = true := by rfl

def hp1Cert_m1_15_117 : List CertTree :=
[(B 0x4940b7513331302d2b 96 (B 0xaba5615a524b 51 D (B 0 60 D (B 0 72 (P 0x6c) (P 0x69)))) (B 0 51 (B 0x36 81 (B 0x54453d 87 (P 0x635d4e3f) (P 0x5b4e37)) (B 0xac4b 87 (B 0x8e695d543f 66 (P 0x704c) (P 0x5b4c)) (B 0x37 66 (P 0xb2a5635b54) (B 0x54b4b2a5635b 72 D (P 0x6a))))) (B 0 81 (B 0xac4b36 87 (B 0x8e695d543f 66 (B 0x4c 60 D (B 0 72 D (X 0 LeafCert.inExtraK0))) (P 0x5b4c)) (B 0x37 66 (P 0x635b54) (B 0x54b44eb2a563 60 (P 0x55) (B 0 72 D (X 0 LeafCert.inExtraK0))))) (B 0x3d 87 (B 0x5d4e3f 66 (P 0x695b45) (B 0 72 (B 0 60 (X 0 (LeafCert.inExtraNotLoss 0x100010004000c000800000000 2 [(-67,-3),(-52,1),(-51,-1)])) (P 0x6f6052)) (B 0xba61 60 (P 0x6f60) (P 0x73726f6354)))) (B 0xb24e 66 (P 0x73725b4c45) (B 0x5b4c 72 (B 0xba61 60 (P 0x6f6454) (P 0x6f636054)) (B 0 60 (P 0x6f636052) (P 0x73706463)))))))),(P 0x4e4b4542403f),(P 0x4e4b4542403f),(P 0xab906c5d58554e49403f3c3a),(P 0x605b524c4b4846403f3d3a3736)]

theorem checkHp1_m1_15_117 : checkKAll (-1) (131) 15 117 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 117)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 117)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_117 = true := by rfl

def hp1Cert_m1_15_120 : List CertTree :=
[(B 0x46433d3c3a3431302d2b282724 60 (B 0x766c4e 72 (P 0x5142) (B 0x605540ba51 51 (P 0x5e36) (B 0x36 66 (P 0x45) (B 0 81 (P 0x48) (B 0 87 (P 0x33) (B 0 96 (P 0x2a) (X 0 LeafCert.inExtraK0))))))) (P 0xa06c5d554e3f)),(P 0x524c494643403d3c3a37),(P 0x49464340),(P 0x4643),(B 0x6652494643403d3c3a3734 60 (P 0x4e3f) (P 0x553f)),(B 0x524f49484643403d3c3a37 72 (P 0x4e) (P 0x6a)),(B 0x433d3433312b282724 30 (P 0x5d514e4b484645423f3c36302d) (B 0x4637302d 96 (P 0x4e4b48403f3c36) (B 0x52403c36 51 (P 0xa09d91634c) (B 0x634c 81 (P 0x4b483a) (P 0xa09d61)))))]

theorem checkHp1_m1_15_120 : checkKAll (-1) (134) 15 120 (Nat.land 0x1200001008201041008000040008000 (rangeMask 15 120)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 120)) (-1))))) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) hp1Cert_m1_15_120 = true := by rfl

def hp0Cert_m1_15 : List (List CertTree) := [hp1Cert_m1_15_30,hp1Cert_m1_15_51,hp1Cert_m1_15_60,hp1Cert_m1_15_66,hp1Cert_m1_15_72,hp1Cert_m1_15_81,hp1Cert_m1_15_87,hp1Cert_m1_15_96,hp1Cert_m1_15_117,hp1Cert_m1_15_120]

theorem checkHp0_m1_15 : checkHp0Cert (-1) 0x1200001008201041008000040008000 15 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [30,51,60,66,72,81,87,96,117,120] hp0Cert_m1_15 = true := by
  unfold hp0Cert_m1_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m1_15_120 ?_
  rfl

def hp0Cert_m1_30 : List (List CertTree) :=
[[(P 0x6a635d514f4e4c4b49)],[],[(P 0x6763575552514e4c494645),(B 0x8575736d67584c494645403f 60 (P 0x6452514b48) D)],[(P 0x6764605e5d5b5a57554f4e4c4948),(P 0x60),(B 0x9a8775736c6764615e5b554f4c4948403f3d3a3937 60 (B 0x5d 51 (P 0x4b) (B 0 66 D (X 0 LeafCert.inExtraK0))) D)],[(P 0x6663615e5a5854514f4e4c494645),(P 0x9672635e5d5a585754514f4e4c494645),(B 0x584e494645 60 (B 0x727063605b55525148 51 D (B 0 66 (P 0x5a) (X 0 LeafCert.inExtraK0))) D),(B 0x966f61605a5551393736 60 (P 0x64) D)],[(P 0x8475705a),(P 0x605b5a5452),(B 0x5855524f 51 (P 0x5a) (P 0x615b5a))],[(P 0x8475615b5a54514c4b4645),(P 0x514e),(P 0x8475615b5a54514c4b4645)],[(B 0x4c494643403d3c3a37 96 (P 0x524f4845) (B 0x524f 87 (P 0x66634e) (B 0xa96642 60 (P 0x756c4b) (P 0x554b)))),(B 0x55464340 87 (P 0x726c67664b48) (B 0x674942 72 (P 0x948d88766f52) (P 0xa084766958524b))),(P 0x69634c4946),(P 0x4c),(P 0x5b544f4c49),(P 0xa3736f6c66554643),(B 0x48454342 72 (P 0x5d57) (B 0xaba8a55752 81 D (P 0x6a61))),(B 0x433f3c37363433302d 51 (P 0x605d5754514e4b4845423d) (B 0xb7423d 96 (P 0x5754514e4b484540) (B 0x484540 72 (P 0x64aba8765d52) (B 0x5d 66 (P 0x6f6d63) (P 0x6ca6a09d6d4c)))))]]

theorem checkHp0_m1_30 : checkHp0Cert (-1) 0x1200001008201041008000040008000 30 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [51,60,66,72,81,87,96,117,120] hp0Cert_m1_30 = true := by rfl

def hp0Cert_m1_51 : List (List CertTree) :=
[[],[(P 0x6a6967666361605d5b4e4c4b)],[(K 0x9d9a917673726f6d6c6a6967615e5d5b5a5855514f4e4c4640),(B 0x756f6661554f4c4645403d 60 (P 0x8e726a696764605e5b58574e4b4842) D)],[(P 0x8176756f6c6761605d585755524f48)],[(B 0x7f766d6c61a5a0756f69635a54524e4b494542 72 D (B 0x58 66 D (K 0))),(B 0x756f635d514e4b4845423f 66 (P 0x908d7372706d6c69) (B 0xa8705e 72 (P 0x4c) (P 0x554f4c)))],[(P 0x847573726f6c69666361605a545249484542),(B 0x55a2756d6661605b524846 60 (P 0x54) D),(P 0x72706f6c6766615b5a),(B 0x93756f6d6661605b524846 60 (P 0x695a) D)],[(P 0x766d6c5e5d514f4e4b)],[(B 0x5d54524e49484342 72 (P 0x57554f4c) (B 0x574c 87 (P 0x615b584b) (B 0xa6736a5b 66 D (P 0x63)))),(P 0x615d575452514e),(P 0x57),(P 0x5d5a57545251),(P 0x5b585552514f)]]

theorem checkHp0_m1_51 : checkHp0Cert (-1) 0x1200001008201041008000040008000 51 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [60,66,72,81,87,96,117,120] hp0Cert_m1_51 = true := by rfl

def hp0Cert_m1_60 : List (List CertTree) :=
[[],[],[(P 0x6f6d6c6a6764615e5b),(P 0x7573726c69676461605d5b5a585755524f4b4948)],[(B 0x725e5b5a514946 72 (P 0x61575554524f4e4b) (P 0x6c6a69676463605855544f4e4c4b)),(B 0x908d76736f6c6763605d4e4c 66 D (X 0 (LeafCert.neither [66,54] [(39,[(-33,1)])] [66,54] [[(39,1),(51,1),(66,1),(80,1),(92,1),(107,1)],[(39,-1),(51,-1),(54,1),(65,1),(77,1),(80,-1),(81,1),(107,-1)]] 0x800100100040008008000000000 1 [(-33,4)]))),(B 0x888275726d6c66635e5a514946 72 (P 0x644e4c) (P 0x76706a6461544f4b))],[(B 0x8475696663605d514b48 72 (P 0x81766a67524c) (B 0x6f524c 81 (P 0x4f) (P 0x5e))),(P 0x706f676664635d5a585752),(P 0x69666361605e5d5b5552),(P 0x84757372706c69666361605a54524b)],[(P 0x675e5d5b5a585554),(P 0x9c63605d5a54514e4b),(P 0x5d),(P 0x73706f6664),(P 0x5d)],[(B 0x5e58555452 72 (P 0x6457) (P 0x6457)),(P 0x5e58),(P 0x67615e5b58555452)]]

theorem checkHp0_m1_60 : checkHp0Cert (-1) 0x1200001008201041008000040008000 60 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [66,72,81,87,96,117,120] hp0Cert_m1_60 = true := by rfl

def hp0Cert_m1_66 : List (List CertTree) :=
[[(P 0x645d5b5a58)]]

theorem checkHp0_m1_66 : checkHp0Cert (-1) 0x1200001008201041008000040008000 66 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [72,81,87,96,117,120] hp0Cert_m1_66 = true := by rfl

def hp0Cert_m1_72 : List (List CertTree) :=
[[(P 0x61),(P 0x6c63605d5a5857)]]

theorem checkHp0_m1_72 : checkHp0Cert (-1) 0x1200001008201041008000040008000 72 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [81,87,96,117,120] hp0Cert_m1_72 = true := by rfl

def hp0Cert_m1_81 : List (List CertTree) :=
[[]]

theorem checkHp0_m1_81 : checkHp0Cert (-1) 0x1200001008201041008000040008000 81 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [87,96,117,120] hp0Cert_m1_81 = true := by rfl

def hp0Cert_m1_87 : List (List CertTree) :=
[[(P 0x6c66)]]

theorem checkHp0_m1_87 : checkHp0Cert (-1) 0x1200001008201041008000040008000 87 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [96,117,120] hp0Cert_m1_87 = true := by rfl

def hp0Cert_m1_96 : List (List CertTree) :=
[[]]

theorem checkHp0_m1_96 : checkHp0Cert (-1) 0x1200001008201041008000040008000 96 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [117,120] hp0Cert_m1_96 = true := by rfl

def hp0Cert_m1_117 : List (List CertTree) :=
[]

theorem checkHp0_m1_117 : checkHp0Cert (-1) 0x1200001008201041008000040008000 117 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [120] hp0Cert_m1_117 = true := by rfl

def hp0Cert_m1_120 : List (List CertTree) :=
[]

theorem checkHp0_m1_120 : checkHp0Cert (-1) 0x1200001008201041008000040008000 120 (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) [] hp0Cert_m1_120 = true := by rfl

def treeCert_m1 : List (List (List CertTree)) := [hp0Cert_m1_15,hp0Cert_m1_30,hp0Cert_m1_51,hp0Cert_m1_60,hp0Cert_m1_66,hp0Cert_m1_72,hp0Cert_m1_81,hp0Cert_m1_87,hp0Cert_m1_96,hp0Cert_m1_117,hp0Cert_m1_120]

theorem checkTree_m1 : checkForSCert (-1) (inExtraK0 (-1)) (inExtra (-1)) (inLoss (-1)) treeCert_m1 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-1 : Int))) = 0x1200001008201041008000040008000 := by rfl
  have hA : (Nat.land 0x1200001008201041008000040008000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200001008201041008000040008000 = [15,30,51,60,66,72,81,87,96,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m1
  refine checkForSCertLoop_cons checkHp0_m1_15 ?_
  refine checkForSCertLoop_cons checkHp0_m1_30 ?_
  refine checkForSCertLoop_cons checkHp0_m1_51 ?_
  refine checkForSCertLoop_cons checkHp0_m1_60 ?_
  refine checkForSCertLoop_cons checkHp0_m1_66 ?_
  refine checkForSCertLoop_cons checkHp0_m1_72 ?_
  refine checkForSCertLoop_cons checkHp0_m1_81 ?_
  refine checkForSCertLoop_cons checkHp0_m1_87 ?_
  refine checkForSCertLoop_cons checkHp0_m1_96 ?_
  refine checkForSCertLoop_cons checkHp0_m1_117 ?_
  refine checkForSCertLoop_cons checkHp0_m1_120 ?_
  rfl

def hp1Cert_p2_0_24 : List CertTree :=
[]

theorem checkHp1_p2_0_24 : checkKAll (2) (26) 0 24 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 24)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (peelOutside (26) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_24 = true := by rfl

def hp1Cert_p2_0_30 : List CertTree :=
[]

theorem checkHp1_p2_0_30 : checkKAll (2) (32) 0 30 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (32) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_30 = true := by rfl

def hp1Cert_p2_0_42 : List CertTree :=
[(P 0x6d6a64615e),(P 0x6a6461)]

theorem checkHp1_p2_0_42 : checkKAll (2) (44) 0 42 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_42 = true := by rfl

def hp1Cert_p2_0_57 : List CertTree :=
[(B 0x675e5b5a5855514f 24 (B 0x66 30 D (B 0 15 (P 0x63) (B 0 42 (P 0x5d) (P 0x54)))) (P 0x6d66)),(P 0x675e5b5a5855),(P 0x5e),(P 0x675e5b5a5855)]

theorem checkHp1_p2_0_57 : checkKAll (2) (59) 0 57 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 57)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_57 = true := by rfl

def hp1Cert_p2_0_72 : List CertTree :=
[(P 0x615d5b58544f4e4c)]

theorem checkHp1_p2_0_72 : checkKAll (2) (74) 0 72 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 72)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_72 = true := by rfl

def hp1Cert_p2_0_84 : List CertTree :=
[(B 0x4c43403c3a34 72 (B 0x64615e5b58554f4b49463f36 15 D (P 0x6a39)) (B 0x4f4b3f36 24 (B 0x615251 15 (P 0x8e786c4239) (P 0x5e5b55494239)) (P 0x756661525142))),(B 0x9c78756d5e4f4c4943403f3a 30 (P 0x6f6a5b57) (P 0x48)),(P 0x5e5b5a58524f4c4b4943),(P 0x76706a6660514f4c49),(P 0x5b58554f4e4c49),(B 0x5e4f4e4c494643403f3a 24 (B 0x70645d 15 D (B 0x5b39 30 (B 0x48 42 (B 0 57 (P 0x45) (X 0 LeafCert.inExtraK0)) (P 0x60)) (P 0x6648))) (P 0x42))]

theorem checkHp1_p2_0_84 : checkKAll (2) (86) 0 84 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 84)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_84 = true := by rfl

def hp1Cert_p2_0_105 : List CertTree :=
[(B 0x45403c373130 84 (P 0x6148bb555249433f3a34) (B 0xa5665243c06f493f3a 24 D (P 0x5842))),(B 0x403734312e2d2b 24 (P 0x57bbb8afacaba99a75613f3d) (B 0xbbb8af614c3d33 30 (B 0xa360585243 84 D (B 0x3a 42 (P 0x4f) (B 0 57 (P 0x55) (B 0 72 (P 0x46) (K 0))))) (P 0x7567525143))),(P 0x9c8d75706152464342403f3d3a3734),(P 0x66605251484342403f3a),(P 0x46),(P 0x5d464342403f),(B 0x5b57524943403f3a373431 24 (P 0x704846) (B 0x4633 42 (P 0x6d695d) (P 0x766d58)))]

theorem checkHp1_p2_0_105 : checkKAll (2) (107) 0 105 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 105)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_105 = true := by rfl

def hp1Cert_p2_0_117 : List CertTree :=
[(B 0x4f403d3634312e2b2725221f1c 105 (P 0x423c3937) (B 0xd046372d1e 30 (P 0x423c) (B 0 57 (P 0x766c5e554c433a) (B 0 15 (B 0xba493921 24 (P 0x916d644b) (P 0x423c2a)) (P 0xb25b4e3a21))))),(B 0x5e4f46403d39373634312e2b27252422 30 (P 0x4542) (P 0x6a634942)),(P 0x55524f4c43403d3a39373634312e2b),(P 0x4f4c49403d3a3937363431),(P 0x40),(P 0x665b5445403d3a39373634),(P 0x4f4c4846403f3d3937363431)]

theorem checkHp1_p2_0_117 : checkKAll (2) (119) 0 117 (Nat.land 0x200200001001000200040041008201 (rangeMask 0 117)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 117)) (2))))) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) hp1Cert_p2_0_117 = true := by rfl

def hp0Cert_p2_0 : List (List CertTree) := [hp1Cert_p2_0_24,hp1Cert_p2_0_30,hp1Cert_p2_0_42,hp1Cert_p2_0_57,hp1Cert_p2_0_72,hp1Cert_p2_0_84,hp1Cert_p2_0_105,hp1Cert_p2_0_117]

theorem checkHp0_p2_0 : checkHp0Cert (2) 0x200200001001000200040041008201 0 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [9,15,24,30,42,57,72,84,105,117] hp0Cert_p2_0 = true := by
  unfold hp0Cert_p2_0
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p2_0_117 ?_
  rfl

def hp0Cert_p2_9 : List (List CertTree) :=
[[],[],[],[(P 0x6361),(P 0x6a666461)],[(P 0x8876736f676461605e585552),(P 0x736f676461605e5a5552)],[(P 0x64615e5857555452),(B 0x766764615855524f4e4b494643 42 (P 0x5451) (P 0x636051)),(P 0x6158555452),(B 0x766764615855524f4e4b4643 42 (P 0x5451) (P 0x636051))],[(B 0x5b554c4b49 24 (P 0x70616052) (P 0x61605251)),(B 0xa6a067a39c756160524c4b494543 30 (P 0x4f) (B 0 42 (P 0x5b) (B 0 57 D (K 0)))),(P 0x615b575552514f4c4b49),(P 0x55),(P 0x76736a5e555251),(P 0x5e5b5855524f4c4b494543)],[(B 0xb7ab4f403f3a393734 24 (P 0x977061605a4b46) (B 0xb2b1ac614b463c 30 (P 0x6652) (P 0x6352))),(B 0x615a3f3d37 30 (P 0x58aea99170605e57524f49) (B 0xb16057524b49 84 (P 0x58514e4c48423a) (B 0xae51423c3a 42 (P 0x4e) (B 0 72 (B 0x4e 57 (P 0x6c) (X 0 LeafCert.inExtraK0)) (P 0x584e))))),(P 0x52514f4c4948433f3d3c),(P 0x6c6a64544f4e49),(P 0x6c6a64544f4e49),(P 0x5a585752514c4948433f3d3c)],[(P 0x4b4542403f),(B 0x5d5a4e4b423f3c3634302d2b 30 (P 0x48464543332e) (B 0x432e 72 (B 0 57 (B 0 42 (P 0xa09f946f63) (P 0x63605549)) (B 0xc155 84 (P 0xaea39467) (P 0x7367))) (B 0xbd5146 57 (B 0x6055 42 (B 0 84 (K 0) (P 0x3a)) (P 0x49)) (P 0x6055)))),(P 0x4543423f3d3c3736343330),(P 0x4e4543423f3d3c),(P 0x4e4543423f3d3c),(P 0xa39d706155433f3d3c3a373634)]]

theorem checkHp0_p2_9 : checkHp0Cert (2) 0x200200001001000200040041008201 9 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [15,24,30,42,57,72,84,105,117] hp0Cert_p2_9 = true := by rfl

def hp0Cert_p2_15 : List (List CertTree) :=
[[],[],[(B 0x76756f6d6a67645b 30 D (K 0x5d)),(P 0x706c6967646360)],[(B 0x8d7570605e5b585755544e 42 D (B 0x76 30 D (K 0)))],[(B 0x91757370615b57544f494846433f3d 57 D (B 0x67 30 D (B 0 42 (K 0x514e) (K 0x514e)))),(B 0x82736f6d6c5b5857544f 30 D (K 0))],[(B 0xb2b1a575615b5a4c4b403d3c3a 30 (P 0x948e706a6957514939) (P 0x91706a6657494839)),(P 0xa39d9c877876706a6966605e5b4f4c4943403f3d3a),(P 0x6a635e5d5b5755514f4e4c4948),(P 0x605e5d5b5755514e4c4948),(P 0x6764605d5b58514b4948464543)],[(B 0x5b524cb7b1aba57570614b46403c3a37342e2d2b25 84 (B 0x5a332a 30 (P 0x24) (B 0x39 42 D (B 0x30 57 D (B 0 72 (P 0x36) (X 0 LeafCert.inExtraK0))))) (P 0x664839332a)),(P 0x676661605b52514f494643403d3c3a),(P 0xa36f695b48464342403d3a39373433),(P 0x45434240),(P 0x67644f),(B 0xa39470665b52484642403d3c3a3937332e2d2b 57 (B 0x6c58 42 (P 0x49) (P 0x5e)) (P 0x6c58))],[(B 0x4036342e2b 84 (P 0xc1aeac9f999675664f433d3a37) (P 0xb75a5754514b4845423f3c39c15b)),(B 0x4cba6349484543403f3d3937363433 72 (P 0x5a) (P 0x6d6a60)),(P 0x48),(P 0x665e5b544c464543),(P 0x4f4b484543403f3d39)]]

theorem checkHp0_p2_15 : checkHp0Cert (2) 0x200200001001000200040041008201 15 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [24,30,42,57,72,84,105,117] hp0Cert_p2_15 = true := by rfl

def hp0Cert_p2_24 : List (List CertTree) :=
[[],[(P 0x827876706a66646361)],[(P 0x73706d6766646361575552),(P 0x706f6c676463615452)],[(B 0x6a9c96908778706663615754524c484643 42 (P 0x4e) (P 0x5a)),(K 0x907672706c6a63615d5a5452514f),(B 0x706c64615d5855524f4e4c4b4643 42 (P 0x5445) (P 0x636054))],[(B 0x70615b57524c494846433a39373433 57 (P 0x66605445) (B 0x514b 42 (B 0x54 72 (P 0x6a605e5a4e423c36) (P 0x64605e5a4e423c36)) (B 0x9c78767266605e54 72 (P 0x36) (P 0x5a)))),(P 0x786f6d6a645e5b5a58575552514c4948464342),(P 0x605e5d5b58575452514e4c4b494846),(B 0x78645b5a57524f4c4846433f3a37 42 (P 0xa09c766a4e3c) (P 0x5e5d58544e3c))],[(B 0xb16651b2a29d615a4b48463f 42 (P 0x584f49) (B 0x634f 57 (P 0x5e) (P 0x605e))),(B 0x70524b43423d3c34 84 (P 0x5755544c3a33) (P 0x73726c6a635b5a544c45)),(P 0x5554514e4c4b494342),(P 0x5554514e4c4b494342),(P 0x767566605e5b5a57524c4b49484643423c3a3734)],[(P 0x5a54514e4c4b4645423f),(P 0x524f4e4b4946),(P 0x8870665752514e4c464342)]]

theorem checkHp0_p2_24 : checkHp0Cert (2) 0x200200001001000200040041008201 24 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [30,42,57,72,84,105,117] hp0Cert_p2_24 = true := by rfl

def hp0Cert_p2_30 : List (List CertTree) :=
[[],[(P 0x69676663605a585755524f)],[(P 0x76736c6a6664635e58575452)],[(P 0x6c6a66645e5b57),(P 0x666463605e5b57)],[(P 0x5a555251),(P 0x635e5b5a5752514c4b494843423f3d3c)],[(P 0x665d5754514e4b49484543423f3d3a39),(B 0x4e4b4948 42 (P 0x5251) (P 0x5752)),(P 0x615e5b4e),(P 0x5a5452514e4b49484543423f3d3a39)]]

theorem checkHp0_p2_30 : checkHp0Cert (2) 0x200200001001000200040041008201 30 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [42,57,72,84,105,117] hp0Cert_p2_30 = true := by rfl

def hp0Cert_p2_42 : List (List CertTree) :=
[[],[],[(P 0x6f6a67666463605e5d5b57554e4c4b494846454342),(P 0x9a908d7675706c6a6966605e5b5754514e4c4846454342)],[(B 0x6a57524f494342 72 (P 0x6c67635d58514e) (P 0x6c676463605855514e)),(P 0x6c67645d5857555452514f),(B 0x78726d6661605e5d5b5a5754524b494645 72 D (K 0))],[(B 0x605d514f4e4c4b49 84 (P 0x6658) (B 0 72 (X 0 LeafCert.inExtraK0) (K 0x91737264))),(P 0x585552)]]

theorem checkHp0_p2_42 : checkHp0Cert (2) 0x200200001001000200040041008201 42 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [57,72,84,105,117] hp0Cert_p2_42 = true := by rfl

def hp0Cert_p2_57 : List (List CertTree) :=
[[(P 0x7573726c664e4c)],[(P 0x6463605e5d5857),(P 0x6a61605d5b5a585755)],[(P 0x72645e5b5a58)]]

theorem checkHp0_p2_57 : checkHp0Cert (2) 0x200200001001000200040041008201 57 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [72,84,105,117] hp0Cert_p2_57 = true := by rfl

def hp0Cert_p2_72 : List (List CertTree) :=
[[],[],[]]

theorem checkHp0_p2_72 : checkHp0Cert (2) 0x200200001001000200040041008201 72 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [84,105,117] hp0Cert_p2_72 = true := by rfl

def hp0Cert_p2_84 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p2_84 : checkHp0Cert (2) 0x200200001001000200040041008201 84 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [105,117] hp0Cert_p2_84 = true := by rfl

def hp0Cert_p2_105 : List (List CertTree) :=
[]

theorem checkHp0_p2_105 : checkHp0Cert (2) 0x200200001001000200040041008201 105 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [117] hp0Cert_p2_105 = true := by rfl

def hp0Cert_p2_117 : List (List CertTree) :=
[]

theorem checkHp0_p2_117 : checkHp0Cert (2) 0x200200001001000200040041008201 117 (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) [] hp0Cert_p2_117 = true := by rfl

def treeCert_p2 : List (List (List CertTree)) := [hp0Cert_p2_0,hp0Cert_p2_9,hp0Cert_p2_15,hp0Cert_p2_24,hp0Cert_p2_30,hp0Cert_p2_42,hp0Cert_p2_57,hp0Cert_p2_72,hp0Cert_p2_84,hp0Cert_p2_105,hp0Cert_p2_117]

theorem checkTree_p2 : checkForSCert (2) (inExtraK0 (2)) (inExtra (2)) (inLoss (2)) treeCert_p2 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(2 : Int))) = 0x200200001001000200040041008201 := by rfl
  have hA : (Nat.land 0x200200001001000200040041008201 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x200200001001000200040041008201 = [0,9,15,24,30,42,57,72,84,105,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p2
  refine checkForSCertLoop_cons checkHp0_p2_0 ?_
  refine checkForSCertLoop_cons checkHp0_p2_9 ?_
  refine checkForSCertLoop_cons checkHp0_p2_15 ?_
  refine checkForSCertLoop_cons checkHp0_p2_24 ?_
  refine checkForSCertLoop_cons checkHp0_p2_30 ?_
  refine checkForSCertLoop_cons checkHp0_p2_42 ?_
  refine checkForSCertLoop_cons checkHp0_p2_57 ?_
  refine checkForSCertLoop_cons checkHp0_p2_72 ?_
  refine checkForSCertLoop_cons checkHp0_p2_84 ?_
  refine checkForSCertLoop_cons checkHp0_p2_105 ?_
  refine checkForSCertLoop_cons checkHp0_p2_117 ?_
  rfl

def hp1Cert_p3_2_84 : List CertTree :=
[(B 0x584b484542 71 (P 0x7a6b6859555250) (B 0xa95543 51 (P 0x69665752) (B 0x57 26 (P 0x60) (B 0x4e 74 (P 0x6440) (B 0x52 29 (P 0x7651) (P 0x6d51)))))),(B 0x6c585451 71 (P 0x6b) (P 0x52)),(P 0x52),(P 0x7a6b595552504f4c4b4845),(P 0x68655652),(P 0x666562534b4a4845)]

theorem checkHp1_p3_2_84 : checkKAll (3) (89) 2 84 (Nat.land 0x100840101024800048900124004804 (rangeMask 2 84)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 84)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_2_84 = true := by rfl

def hp1Cert_p3_2_92 : List CertTree :=
[(P 0x6556534b4845443c3b)]

theorem checkHp1_p3_2_92 : checkKAll (3) (97) 2 92 (Nat.land 0x100840101024800048900124004804 (rangeMask 2 92)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_2_92 = true := by rfl

def hp1Cert_p3_2_102 : List CertTree :=
[(B 0x423d3c3433 26 (P 0xaca7a49e91785d4b453f3736) (B 0x4e45 92 (P 0x6e535043403b3a3732) (B 0x37 32 (P 0x6e694f4b4836) (B 0x4b 74 (P 0x77655655524944) (B 0x49 44 (P 0x9a8a706f52) (B 0x52 51 (P 0x979574bf9a6962) (B 0x3fbf695b 47 (P 0x55) (P 0x605755)))))))),(B 0xac6c4b45423f3d3c393736 26 (P 0x5d57514e43) (B 0x584340 51 (P 0x69) (P 0x67))),(B 0x785d574946454342403f 32 (P 0xa15b5a3c) (P 0x5b5a543c)),(P 0x63514e484645),(P 0x9177736e6a5449464543423f),(P 0x49),(P 0x54504c4947464543423f),(P 0x564946454443423f3d),(B 0x655f4946454342413f3a 32 (P 0x6e543c) (P 0x5a543c)),(B 0x6c423f343331 26 (P 0x735749484645403d3c) (B 0x4536 54 (P 0x65b2af5d5c4e) (B 0x4e 32 (P 0x5a57afa37a54433c) (B 0x543c 71 (P 0x686665575250473a) (B 0x4b3d 29 (B 0x5143 47 (P 0x5a55) (B 0x7163 74 (P 0x49) (P 0x52))) (P 0x5b57514c4843)))))),(B 0x5f565350443b3332312e2d 51 (P 0x686559) (P 0x786e65))]

theorem checkHp1_p3_2_102 : checkKAll (3) (107) 2 102 (Nat.land 0x100840101024800048900124004804 (rangeMask 2 102)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 102)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_2_102 = true := by rfl

def hp1Cert_p3_2_107 : List CertTree :=
[(B 0x564744413c35342d2c2b 84 (P 0x484645433f3a36) D),(B 0x4744413c3a3635 84 (P 0x4845433f) D),(P 0x5648474544413f3c),(B 0x4744413c3a 84 (P 0x484543403f) D),(P 0x5f564744413c35332e)]

theorem checkHp1_p3_2_107 : checkKAll (3) (112) 2 107 (Nat.land 0x100840101024800048900124004804 (rangeMask 2 107)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 107)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 107)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_2_107 = true := by rfl

def hp1Cert_p3_2_116 : List CertTree :=
[(B 0x564d3e3c3b38342e2c2b 51 (P 0x68655950) (B 0 54 (P 0x6b685c53) (B 0 84 (P 0x716f6c66575148) (B 0 102 (P 0x434240362d) D)))),(B 0x4d3e3c3b383731 51 (P 0x65625953) (B 0 54 (P 0x68655c56) (B 0 84 (P 0x746660575148) (B 0 102 (P 0x423f3630) D)))),(B 0x49433e3c3b3836342d2c2b 84 (P 0x30) D),(B 0x433e3c3b383634 84 (P 0x4f33) D),(B 0x433e3c3b383634 84 (P 0x3f3330) D),(B 0x3e3c3b3836342d2c 84 (P 0x4830) D),(B 0x4d473e3b38342d2c252322211f 54 (P 0x534e44) (P 0x65605d5c5a564e)),(B 0x4d3e3c3b382c 51 (P 0x68655950) (B 0x5f 54 (P 0x6b685c53) (B 0 84 (P 0x716c66575148) (B 0 102 (P 0x4542362d) D))))]

theorem checkHp1_p3_2_116 : checkKAll (3) (121) 2 116 (Nat.land 0x100840101024800048900124004804 (rangeMask 2 116)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 116)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 116)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_2_116 = true := by rfl

def hp0Cert_p3_2 : List (List CertTree) := [hp1Cert_p3_2_84,hp1Cert_p3_2_92,hp1Cert_p3_2_102,hp1Cert_p3_2_107,hp1Cert_p3_2_116]

theorem checkHp0_p3_2 : checkHp0Cert (3) 0x100840101024800048900124004804 2 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [11,14,26,29,32,44,47,51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_2 = true := by
  unfold hp0Cert_p3_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_2_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_2_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_2_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_2_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_2_116 ?_
  rfl

def hp1Cert_p3_11_84 : List CertTree :=
[(B 0x645855514e494643403f3d3a37 54 (P 0x8e726f63605452) (B 0xb0956f676354 32 (P 0x3c) (P 0x61))),(B 0x554e 47 (P 0x64635f5e5a) (P 0x7671666463)),(P 0x5855),(P 0x4f4e4c),(P 0x4f4e),(P 0x615d55525146),(P 0x7a6b686559585552504746),(P 0x7a6c656256514e4d49423f3a37),(B 0x625f534a4642403f 51 (B 0x78756e65 26 (P 0x4e4c4845) (B 0x724f4e45 44 (P 0x6660) (B 0x60 29 D (B 0 32 D (B 0 47 (P 0x63) (B 0 71 (P 0x52) (X 0 LeafCert.inExtraK0))))))) (P 0x78746e65))]

theorem checkHp1_p3_11_84 : checkKAll (3) (98) 11 84 (Nat.land 0x100840101024800048900124004804 (rangeMask 11 84)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 84)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_11_84 = true := by rfl

def hp1Cert_p3_11_92 : List CertTree :=
[(B 0x5653504845444240 29 (P 0x6554514f) (P 0x908f6f5751))]

theorem checkHp1_p3_11_92 : checkKAll (3) (106) 11 92 (Nat.land 0x100840101024800048900124004804 (rangeMask 11 92)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_11_92 = true := by rfl

def hp1Cert_p3_11_102 : List CertTree :=
[(B 0x5d42403f 71 (P 0x83817a7365594e4947) (B 0 77 (P 0x4f4e4c4a49) (B 0xb073 47 (P 0x5e4eafa0785a49) (B 0 51 (P 0x5950) (B 0xafa07864 32 (P 0x524f3d) (B 0x544e3d 54 D (P 0x6f))))))),(B 0x6657514e4846454342403f3d 47 (P 0x5f5e4c49) (P 0x71634c)),(B 0xaf69665d5a4e42403f 47 (P 0x55544f) (B 0x75635554 74 (P 0x4d) (P 0x5b))),(P 0x83746f52514e),(P 0x4e),(P 0x4e4d),(P 0x625f4c4a),(B 0x5d57514e4846454342403f 44 (P 0x49) (B 0x6649 47 (P 0x5f5e4c) (P 0x605e4c))),(B 0xa06e5f5653504644403d3b 26 D (B 0x4e3f 77 D (P 0x7449)))]

theorem checkHp1_p3_11_102 : checkKAll (3) (116) 11 102 (Nat.land 0x100840101024800048900124004804 (rangeMask 11 102)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_11_102 = true := by rfl

def hp1Cert_p3_11_107 : List CertTree :=
[(B 0x5f50494744413f3a3735302c2b282322 84 (P 0x9c7a6f6c585127) D),(B 0x56524f4745444341403d 84 (P 0x3f) D),(B 0x474544413635302c2b 84 (P 0x57565251423f2a) D),(P 0x9c7a6f6c605651474442413f352c2b2a28),(B 0x56504744413a35302c2b23 84 (P 0x7a6f6c5f51493f37362a27) D),(B 0x55af9b5f5d5047444137363531 26 (P 0x4e4c) (B 0x4e3f 29 (P 0x4c) (B 0x3d 54 (B 0x56 44 D (B 0x60 32 (P 0x40) (B 0 47 (P 0x54) (B 0 71 (P 0x4f) (B 0 74 D (B 0 77 D (B 0 84 D (B 0 92 D (X 0 LeafCert.inExtraK0))))))))) (P 0x656056))))]

theorem checkHp1_p3_11_107 : checkKAll (3) (121) 11 107 (Nat.land 0x100840101024800048900124004804 (rangeMask 11 107)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 107)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 107)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_11_107 = true := by rfl

def hp1Cert_p3_11_116 : List CertTree :=
[(B 0x453f3e3b3a38 84 (P 0x5148) D),(B 0x45433f3e3d3b 84 (P 0x48) D),(P 0x56544e4d473f3e3b38),(B 0x564d473e3b3834 51 (P 0x5f5950) (B 0 54 (P 0x625c53) (B 0 84 (P 0x575148) (B 0 102 (P 0x453f3d36) D))))]

theorem checkHp1_p3_11_116 : checkKAll (3) (130) 11 116 (Nat.land 0x100840101024800048900124004804 (rangeMask 11 116)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_11_116 = true := by rfl

def hp0Cert_p3_11 : List (List CertTree) := [hp1Cert_p3_11_84,hp1Cert_p3_11_92,hp1Cert_p3_11_102,hp1Cert_p3_11_107,hp1Cert_p3_11_116]

theorem checkHp0_p3_11 : checkHp0Cert (3) 0x100840101024800048900124004804 11 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [14,26,29,32,44,47,51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_11 = true := by
  unfold hp0Cert_p3_11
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
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_11_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_11_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_11_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_11_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_11_116 ?_
  rfl

def hp1Cert_p3_14_84 : List CertTree :=
[(P 0x78736763605d5751),(B 0x7a636054514c494342403f3d3a 51 (P 0x786e615e) (B 0x5e 47 (P 0x695b574b) (B 0 54 (B 0 44 (P 0xad9d8e767570) (P 0x7067666252)) (P 0x9d8e7161)))),(P 0x76706e69665755514f),(P 0x52514c49),(P 0x52514c49),(P 0x7a6b68645b5755),(P 0x7a716c656258564d4c4944423f3a),(B 0x65625f4c4a 51 (B 0x7875726e 44 (P 0x6360) (P 0x6660)) (P 0x746e))]

theorem checkHp1_p3_14_84 : checkKAll (3) (101) 14 84 (Nat.land 0x100840101024800048900124004804 (rangeMask 14 84)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_14_84 = true := by rfl

def hp1Cert_p3_14_92 : List CertTree :=
[(B 0x56535048454443 29 (P 0x5f5857514c49) (P 0x908f6f5751))]

theorem checkHp1_p3_14_92 : checkKAll (3) (109) 14 92 (Nat.land 0x100840101024800048900124004804 (rangeMask 14 92)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_14_92 = true := by rfl

def hp1Cert_p3_14_102 : List CertTree :=
[(B 0x5d554e494846434240 71 (P 0x57524f) (B 0x9e64 47 (P 0x54) (P 0xa676))),(B 0x514e 44 (P 0x54) (P 0x636058)),(P 0x514e),(B 0x6f675551494342403936 54 (P 0x63625c3d3a) (P 0x8b76634f3d)),(P 0x67635e5554514e49464342403f39),(P 0x55514e49484342403f3d),(P 0x60584e4948464342403f),(P 0xa6769e73686452514e49423f39),(P 0x4d4946423f3934),(P 0x6f6e65625f5d4943423f393130),(P 0x514e),(B 0x503b39302d2a28 29 (P 0x56534e24) (B 0x4342 74 (P 0x7774a75eac6856535234) (B 0x5d56 54 (B 0x7775716f654847443a 44 D (P 0x60)) (P 0x6053b1ada79077))))]

theorem checkHp1_p3_14_102 : checkKAll (3) (119) 14 102 (Nat.land 0x100840101024800048900124004804 (rangeMask 14 102)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_14_102 = true := by rfl

def hp1Cert_p3_14_107 : List CertTree :=
[(B 0x5548474644434241 84 (P 0x5445) D),(B 0x4c 84 (P 0x51) D),(B 0x5652484744434140 84 (P 0x42) D),(P 0x9c7a6c6056544745444241352e2c2b),(B 0 84 (P 0x51) D),(B 0x5d4847444341393534 54 (B 0x75716256 74 (P 0xac77726f) (B 0x776f 26 (P 0x4e42) (P 0x3a))) (P 0x656356))]

theorem checkHp1_p3_14_107 : checkKAll (3) (124) 14 107 (Nat.land 0x100840101024800048900124004804 (rangeMask 14 107)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 107)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 107)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_14_107 = true := by rfl

def hp1Cert_p3_14_116 : List CertTree :=
[(P 0x4f4d494743),(B 0x4843423e3b3a3938343331 84 (P 0x544f463f) D),(B 0x4843423e3b3a39383433 84 (P 0x493f) D),(P 0x52484342403e),(B 0x4843423e3b3a3938 47 D (P 0x4f40)),(P 0x4d4947),(B 0x4d473e 29 (B 0x49464340 47 D (P 0x55)) (P 0x6443))]

theorem checkHp1_p3_14_116 : checkKAll (3) (133) 14 116 (Nat.land 0x100840101024800048900124004804 (rangeMask 14 116)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 116)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 116)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_14_116 = true := by rfl

def hp0Cert_p3_14 : List (List CertTree) := [hp1Cert_p3_14_84,hp1Cert_p3_14_92,hp1Cert_p3_14_102,hp1Cert_p3_14_107,hp1Cert_p3_14_116]

theorem checkHp0_p3_14 : checkHp0Cert (3) 0x100840101024800048900124004804 14 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [26,29,32,44,47,51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_14 = true := by
  unfold hp0Cert_p3_14
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_14_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_14_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_14_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_14_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_14_116 ?_
  rfl

def hp1Cert_p3_26_84 : List CertTree :=
[(P 0x7a6f6c6663605d5a5754514e49464543),(P 0x706f6c676462605d554e49),(P 0x5f5d5a555451),(P 0x645e5d5b5755545351),(P 0x504e4c49474645),(P 0x7a736c65605d58514e4c46454443),(P 0x6f6e62605d58555453514f4e)]

theorem checkHp1_p3_26_84 : checkKAll (3) (113) 26 84 (Nat.land 0x100840101024800048900124004804 (rangeMask 26 84)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 84)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 84)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_26_84 = true := by rfl

def hp1Cert_p3_26_92 : List CertTree :=
[(B 0x695d5a4946453f3c322e2d2b 84 (P 0x5751302a) D),(P 0x5f58575655)]

theorem checkHp1_p3_26_92 : checkKAll (3) (121) 26 92 (Nat.land 0x100840101024800048900124004804 (rangeMask 26 92)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_26_92 = true := by rfl

def hp1Cert_p3_26_102 : List CertTree :=
[(B 0xb05d5a4e4b42 47 (P 0xa68c80786361555249) (B 0x63afa16955 92 (P 0x6a605f53) (B 0x4f49 44 (B 0 84 (P 0x6c58) (P 0x5b4c)) (P 0x6a6652)))),(P 0x7675726f69605e5d5a57494846453f3736),(P 0x9d9a96867f787563615a4c4b4946453f37),(P 0x6f6e69655d5a58534f49464542413f),(P 0x69686564635d4947464542),(P 0x6f6e69655d5a58534f49464542413f),(P 0x746f66544e4cb5b0916c605d57494846423f37),(B 0x5f5d5046423f3231 54 (B 0x716e6b655c4e494744 74 D (P 0x6f)) (B 0 74 (P 0x66b0a49b97777556534e49) (P 0x786ea160b0aca7a290776f56)))]

theorem checkHp1_p3_26_102 : checkKAll (3) (131) 26 102 (Nat.land 0x100840101024800048900124004804 (rangeMask 26 102)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_26_102 = true := by rfl

def hp1Cert_p3_26_107 : List CertTree :=
[(B 0x504e4746454441 84 (P 0x66605751) D),(B 0x6e675b58504e4947464544413f3a3735 71 (P 0x4340) (P 0x82766455)),(P 0x5550),(P 0x6e6c6760585551504e4947464544413a37),(B 0x5f58504e49474644413f3a35 84 (P 0x574536) D),(B 0xa09b5faf695d504e474441 54 (B 0x7556 74 (P 0x6f) (P 0x77)) (P 0x656056))]

theorem checkHp1_p3_26_107 : checkKAll (3) (136) 26 107 (Nat.land 0x100840101024800048900124004804 (rangeMask 26 107)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_26_107 = true := by rfl

def hp1Cert_p3_26_116 : List CertTree :=
[(B 0x4d47 107 (B 0x49 44 (P 0x585552) (B 0xa652 47 (B 0 74 (P 0x6a) (P 0x8b70)) (P 0x5b55))) (P 0x5ba94f49)),(B 0x4d494746453f3e3b 74 (P 0x4f4c) (P 0x9a706152)),(B 0x645e4d4c49474645 74 (P 0x52) (P 0x6a58)),(P 0x9f65605d544e4d4746453f3e3b3837),(B 0x564d4746 44 (P 0x645b55524c) (B 0x585249 47 D (P 0x5b4c)))]

theorem checkHp1_p3_26_116 : checkKAll (3) (145) 26 116 (Nat.land 0x100840101024800048900124004804 (rangeMask 26 116)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (3))))) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) hp1Cert_p3_26_116 = true := by rfl

def hp0Cert_p3_26 : List (List CertTree) := [hp1Cert_p3_26_84,hp1Cert_p3_26_92,hp1Cert_p3_26_102,hp1Cert_p3_26_107,hp1Cert_p3_26_116]

theorem checkHp0_p3_26 : checkHp0Cert (3) 0x100840101024800048900124004804 26 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [29,32,44,47,51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_26 = true := by
  unfold hp0Cert_p3_26
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_26_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_26_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_26_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_26_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p3_26_116 ?_
  rfl

def hp0Cert_p3_29 : List (List CertTree) :=
[[(B 0x6f6c63524f4c4843 54 (P 0x615e5b5853514e) (B 0x74669e9d9776757049 51 (P 0x46) (K 0x51))),(P 0x605f5a575552514f),(P 0x60),(P 0x4e4c),(B 0x7a736b68595450484743 44 (P 0x5a57554c3f) (P 0x6765646058574c3f)),(P 0x71706d669e97948d6c655654524d4844433d),(B 0x9d5f5b545251 51 (B 0x786e65 44 (P 0x605e) (P 0x666057)) (P 0x78746e65))],[(B 0x5756545352 51 (P 0x6f5f) (P 0x655f))],[(P 0x636058555452514f4e),(P 0x9a756f63605e5d5a58494846423f39),(P 0x837675625d58575250494845423f),(P 0x56535249484645423f),(P 0x696861595857514e49484645),(P 0x6f69655d585753525149484645423f),(B 0x6f5d5a5849484645423f39 51 (P 0x64625b5750) (P 0x917169605e573a)),(B 0x5d494645423f3931 71 (P 0x63a49d96766c6864564e43) (B 0x554e43 51 (P 0x57ada36e6962583a) (B 0x76a99b6e5856533a 44 (P 0x33) (B 0x60 47 (B 0x63 54 (P 0x47) (B 0 74 (B 0 84 (X 0 LeafCert.inExtraK0) (P 0x36)) (P 0x40))) (P 0x63)))))],[(B 0x70615756524f 71 (P 0x5b) (P 0x5e)),(P 0x57565352),(P 0x565452),(B 0x5d52504e4948474443 44 D (P 0x656051))],[]]

theorem checkHp0_p3_29 : checkHp0Cert (3) 0x100840101024800048900124004804 29 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [32,44,47,51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_29 = true := by rfl

def hp0Cert_p3_32 : List (List CertTree) :=
[[(B 0x75726963615e5755524f4b43423f3c36 51 (P 0x46) (B 0x5b58543a 54 (P 0x49) (B 0x3d 71 (X 0x5a4034 LeafCert.inExtraK0) (K 0x665a40)))),(B 0x927670696664615e5a55524f4b4342403f3c 54 (P 0x453d3a) (B 0x75716a3d 51 D (K 0x3a))),(P 0x59575552514f4c4b48464342403f3d3c),(P 0x454342403f),(B 0x7a736b6866615a574c4b43 51 (P 0x535146) (B 0x769790725446 47 (P 0x42) (B 0 54 (P 0x49) (X 0 LeafCert.inExtraK0)))),(B 0xb398948d7a736c6966655a4b433c 44 (P 0x4f4c49403633) (B 0x9f8e7774605e5133 51 D (B 0x3a 54 D (B 0 47 (K 0x4c36) (K 0x4c36))))),(B 0x6c4b4a3c3130 71 (P 0x6662615e41403d34) (B 0x706561a37a7369665a40 47 (P 0x53a9767574625f423633) (B 0x958b8874574c4236 44 (P 0x4f33) (B 0x5433 51 D (B 0x3a 54 D (K 0))))))],[(P 0x655a575655)],[(B 0x6f66605d555452514f4e4c4b49464540 54 D (P 0x61)),(P 0x605a54524f4e4c4b494645),(P 0x75676663605e5d5a544e4b4946454342403f3d3c),(B 0x5f56555250 44 (P 0x51) (P 0x60))],[(P 0x5b58545250),(P 0x5a565352),(P 0x56),(B 0x5a52504b494746 54 (P 0x75716256) (P 0x65636056))],[(P 0x55524f4d),(P 0xa694705a55524d4c4b4645),(P 0x5a564f4d4c4b),(B 0 44 (P 0x645855) (P 0x52))]]

theorem checkHp0_p3_32 : checkHp0Cert (3) 0x100840101024800048900124004804 32 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [44,47,51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_32 = true := by rfl

def hp0Cert_p3_44 : List (List CertTree) :=
[[(P 0x6f6d6c676665605453524f4c494846454342413f),(P 0x6b6a66625c5b585756535247454443423f),(P 0x5a5958575552),(P 0x71706c6a676261605e5d5b58575652514c4948454443423f),(P 0x6f6d6c676665605453524f4c494846454342413f)],[(B 0x625f5148 84 (P 0x6f65616045) D),(P 0x6561)],[(B 0x69625f5d5a55494841 71 (P 0x52514e) (P 0x817877766f676460584e)),(P 0x474644),(P 0x6967645b595755545251504e),(P 0x6f69666562605d5b5a575451),(B 0x6f69665d5a57494846 71 (P 0x605e524e) (P 0x6460554e)),(B 0x6e69635d5a565549484644 71 (P 0x52514f4e) (P 0x584e))],[(P 0x6665625e5756555251),(P 0x595857565049),(B 0x6e6a675f5856515049474441 84 (P 0x48) D)],[(P 0x57),(P 0x5857)]]

theorem checkHp0_p3_44 : checkHp0Cert (3) 0x100840101024800048900124004804 44 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [47,51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_44 = true := by rfl

def hp0Cert_p3_47 : List (List CertTree) :=
[[(P 0x574f4c4b484645423f),(P 0x44423f),(P 0x72706b696866635e5b5a595855514e4c4b4845),(K 0x696766656463605e5d5b5a585655514f4b48454342),(P 0x5453514f4c4b4a49484542403f)],[(B 0x68ac7269646362615f5a544b444241403d 71 (P 0x5b5855) (P 0x6d6a5855)),(B 0x6b6563615f5e5c5a54504b4947 84 (P 0x45) D)],[(B 0x625d5a504b3f3d 71 (P 0x706f6c6b6a594e) (P 0x69675f5958554e)),(P 0x636261605d5c443f),(P 0x706f6c6a69645e5b5a),(P 0x6f6e6d6a655d5b5a55),(P 0x60),(B 0x69645f5d5a4c4b4946 74 (P 0x514e) (P 0x8b7770))],[(P 0x63625c5b5a58),(B 0x63605f5a5855 54 (P 0x5b56) (P 0x6556))],[(P 0x69625c5a565453524f4d4c4b),(P 0x5b5856)]]

theorem checkHp0_p3_47 : checkHp0Cert (3) 0x100840101024800048900124004804 47 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [51,54,71,74,77,84,92,102,107,116] hp0Cert_p3_47 = true := by rfl

def hp0Cert_p3_51 : List (List CertTree) :=
[[(P 0x6c65605f5e5957545351504f4c484645),(P 0x6f6e68676662605e5957545351504f4c484645444342)],[(P 0x544f)],[(P 0x69605f5e5b595855504f),(P 0x6e5e5d5b5a59585554),(P 0x6462605f5e5d5b5a55504f),(P 0x63625f5d5a554f45)],[(P 0x9278746e65625f595655504f),(P 0x5a595856)],[(P 0x655c59585655535250)]]

theorem checkHp0_p3_51 : checkHp0Cert (3) 0x100840101024800048900124004804 51 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [54,71,74,77,84,92,102,107,116] hp0Cert_p3_51 = true := by rfl

def hp0Cert_p3_54 : List (List CertTree) :=
[[(P 0x545251504f)],[],[(P 0x6a),(P 0x685f5e5c5b),(B 0x605f5e5c 74 (P 0x77) (P 0x6a))],[(P 0x5c),(P 0x62605c56),(P 0x5c)]]

theorem checkHp0_p3_54 : checkHp0Cert (3) 0x100840101024800048900124004804 54 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [71,74,77,84,92,102,107,116] hp0Cert_p3_54 = true := by rfl

def hp0Cert_p3_71 : List (List CertTree) :=
[[(P 0x6e5f)],[(P 0x67635f5b5a5856)],[(B 0x8877746f6c696455 84 (P 0x605b) (P 0x675b)),(P 0x6d696764636260),(P 0x77736c6a69645f)],[],[(P 0x65)]]

theorem checkHp0_p3_71 : checkHp0Cert (3) 0x100840101024800048900124004804 71 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [74,77,84,92,102,107,116] hp0Cert_p3_71 = true := by rfl

def hp0Cert_p3_74 : List (List CertTree) :=
[[],[],[],[],[(P 0x66)]]

theorem checkHp0_p3_74 : checkHp0Cert (3) 0x100840101024800048900124004804 74 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [77,84,92,102,107,116] hp0Cert_p3_74 = true := by rfl

def hp0Cert_p3_77 : List (List CertTree) :=
[[],[(P 0x66)],[(P 0x6664625d5c),(P 0x635f)],[],[]]

theorem checkHp0_p3_77 : checkHp0Cert (3) 0x100840101024800048900124004804 77 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [84,92,102,107,116] hp0Cert_p3_77 = true := by rfl

def hp0Cert_p3_84 : List (List CertTree) :=
[[],[(P 0x7570696564)],[],[(P 0x716765)]]

theorem checkHp0_p3_84 : checkHp0Cert (3) 0x100840101024800048900124004804 84 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [92,102,107,116] hp0Cert_p3_84 = true := by rfl

def hp0Cert_p3_92 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p3_92 : checkHp0Cert (3) 0x100840101024800048900124004804 92 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [102,107,116] hp0Cert_p3_92 = true := by rfl

def hp0Cert_p3_102 : List (List CertTree) :=
[[]]

theorem checkHp0_p3_102 : checkHp0Cert (3) 0x100840101024800048900124004804 102 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [107,116] hp0Cert_p3_102 = true := by rfl

def hp0Cert_p3_107 : List (List CertTree) :=
[]

theorem checkHp0_p3_107 : checkHp0Cert (3) 0x100840101024800048900124004804 107 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [116] hp0Cert_p3_107 = true := by rfl

def hp0Cert_p3_116 : List (List CertTree) :=
[]

theorem checkHp0_p3_116 : checkHp0Cert (3) 0x100840101024800048900124004804 116 (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) [] hp0Cert_p3_116 = true := by rfl

def treeCert_p3 : List (List (List CertTree)) := [hp0Cert_p3_2,hp0Cert_p3_11,hp0Cert_p3_14,hp0Cert_p3_26,hp0Cert_p3_29,hp0Cert_p3_32,hp0Cert_p3_44,hp0Cert_p3_47,hp0Cert_p3_51,hp0Cert_p3_54,hp0Cert_p3_71,hp0Cert_p3_74,hp0Cert_p3_77,hp0Cert_p3_84,hp0Cert_p3_92,hp0Cert_p3_102,hp0Cert_p3_107,hp0Cert_p3_116]

theorem checkTree_p3 : checkForSCert (3) (inExtraK0 (3)) (inExtra (3)) (inLoss (3)) treeCert_p3 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(3 : Int))) = 0x100840101024800048900124004804 := by rfl
  have hA : (Nat.land 0x100840101024800048900124004804 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x100840101024800048900124004804 = [2,11,14,26,29,32,44,47,51,54,71,74,77,84,92,102,107,116] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p3
  refine checkForSCertLoop_cons checkHp0_p3_2 ?_
  refine checkForSCertLoop_cons checkHp0_p3_11 ?_
  refine checkForSCertLoop_cons checkHp0_p3_14 ?_
  refine checkForSCertLoop_cons checkHp0_p3_26 ?_
  refine checkForSCertLoop_cons checkHp0_p3_29 ?_
  refine checkForSCertLoop_cons checkHp0_p3_32 ?_
  refine checkForSCertLoop_cons checkHp0_p3_44 ?_
  refine checkForSCertLoop_cons checkHp0_p3_47 ?_
  refine checkForSCertLoop_cons checkHp0_p3_51 ?_
  refine checkForSCertLoop_cons checkHp0_p3_54 ?_
  refine checkForSCertLoop_cons checkHp0_p3_71 ?_
  refine checkForSCertLoop_cons checkHp0_p3_74 ?_
  refine checkForSCertLoop_cons checkHp0_p3_77 ?_
  refine checkForSCertLoop_cons checkHp0_p3_84 ?_
  refine checkForSCertLoop_cons checkHp0_p3_92 ?_
  refine checkForSCertLoop_cons checkHp0_p3_102 ?_
  refine checkForSCertLoop_cons checkHp0_p3_107 ?_
  refine checkForSCertLoop_cons checkHp0_p3_116 ?_
  rfl

end Gk04
