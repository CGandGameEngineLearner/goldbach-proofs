import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m36_47_102 : List CertTree :=
[(B 0x5140363331 71 (P 0x453d) (B 0x614b 87 D (B 0x3c 65 D (B 0x3f 57 (P 0x5a53443e) (B 0x60 80 (B 0x50494643 95 D (K 0x3a)) (B 0x494643 95 (K 0x3a3734) (K 0x3a3734))))))),(P 0x474644413a38373130),(B 0x6f60584d463f3d37 80 (P 0x5b4e4b49453a) (B 0x5d5b4e493a 71 (P 0x4b) (K 0x45))),(X 0x6361524c4b49464543403f LeafCert.inExtraK0),(B 0x8580625f5d50463e3d 71 (X 0x54524b LeafCert.inExtraK0) (K 0x453c)),(B 0x635c5a59514a3d3837 71 (P 0x4b433f) (B 0x3c 65 (P 0x453f) (B 0x3f 80 (X 0x49 (LeafCert.inLossNotExtra [26] [(65,[(-54,-1)])] [65] [[(26,1),(32,1),(59,1),(65,2),(71,1),(81,1),(87,1)]])) (K 0x4943)))),(B 0x423f3d37 86 (P 0x5a584a3834) (B 0x34 71 (B 0x615958524b43403c 65 D (B 0 80 (X 0x3a LeafCert.inExtraK0) (X 0x3a LeafCert.inExtraK0))) (B 0x82716261524e4b433c 65 (P 0x4d3a) (P 0x503a)))),(B 0x535136 57 (P 0x44413f3e37) (B 0x94504137 87 (P 0x423f3d3c) (B 0x5d3c 71 (P 0x4b) (B 0 80 D (B 0 65 (B 0x453f 86 D (K 0x3d)) (B 0x453f 86 (K 0x433d) (K 0x433d)))))))]

theorem checkHp1_m36_47_102 : checkKAll (-36) (113) 47 102 (Nat.land 0x30484080c100860204800000000000 (rangeMask 47 102)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 102)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 102)) (-36))))) (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) hp1Cert_m36_47_102 = true := by rfl

def hp1Cert_m36_47_107 : List CertTree :=
[(B 0x4b352c251b16 102 (B 0x615133312e2d15 57 (P 0x32) (B 0x6041 87 D (B 0x3c 65 D (B 0x3f 80 (B 0x4c43 95 D (K 0x3a)) (B 0x4c43 95 (K 0x3a34) (K 0x3a34)))))) D),(B 0x6551473533312e 57 (P 0x32) (B 0x4437 87 D (B 0x3c 86 D (B 0 80 (B 0x4e43 65 D (B 0x40 95 D (K 0x3a))) (B 0x4e43 65 (B 0x403f 95 (K 0x3a34) (K 0x3a34)) (B 0x403f 95 (K 0x3a34) (K 0x3a34)))))))]

theorem checkHp1_m36_47_107 : checkKAll (-36) (118) 47 107 (Nat.land 0x30484080c100860204800000000000 (rangeMask 47 107)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 107)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 107)) (-36))))) (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) hp1Cert_m36_47_107 = true := by rfl

def hp1Cert_m36_47_110 : List CertTree :=
[(B 0x31291b1913 102 (P 0x5c5b58545351494441403a3332302e2d2b15) D),(B 0x4b36332e 57 (P 0x2f) (P 0x62605a53413e32)),(B 0x291b1913 102 (P 0x6f616051474544353331302d2b15) D)]

theorem checkHp1_m36_47_110 : checkKAll (-36) (121) 47 110 (Nat.land 0x30484080c100860204800000000000 (rangeMask 47 110)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (-36))))) (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) hp1Cert_m36_47_110 = true := by rfl

def hp1Cert_m36_47_116 : List CertTree :=
[(B 0x3027221b1a 102 (P 0x78655a514e433f3c3b36332c24) D),(B 0x6f603b38312d2c25 71 (B 0x61524f3c2e 86 D (B 0x4b433d 65 D (B 0 95 (P 0x2b) (B 0 87 (X 0x33 LeafCert.inExtraK0) (X 0x33 LeafCert.inExtraK0))))) (P 0x655a5652403c2e)),(B 0x47312c252322 102 (B 0x56968e653b2d24 57 (P 0x413220) (P 0x6f605c4d43372e)) D),(B 0x4b43423e3c33 102 (P 0x4536) D)]

theorem checkHp1_m36_47_116 : checkKAll (-36) (127) 47 116 (Nat.land 0x30484080c100860204800000000000 (rangeMask 47 116)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 116)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 116)) (-36))))) (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) hp1Cert_m36_47_116 = true := by rfl

def hp1Cert_m36_47_117 : List CertTree :=
[(B 0x4b433f34302d28 102 (P 0x46403d3c33) D),(P 0x383430),(B 0x5d46a05a514e433f3d3c363433302d 65 (P 0x4c2b) (P 0x5f2b)),(P 0x5a5251504e443f3d3c3430),(P 0x32302d),(B 0x302d2c 102 (P 0x33) D)]

theorem checkHp1_m36_47_117 : checkKAll (-36) (128) 47 117 (Nat.land 0x30484080c100860204800000000000 (rangeMask 47 117)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 117)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 117)) (-36))))) (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) hp1Cert_m36_47_117 = true := by rfl

def hp0Cert_m36_47 : List (List CertTree) := [hp1Cert_m36_47_102,hp1Cert_m36_47_107,hp1Cert_m36_47_110,hp1Cert_m36_47_116,hp1Cert_m36_47_117]

theorem checkHp0_m36_47 : checkHp0Cert (-36) 0x30484080c100860204800000000000 47 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [50,57,65,66,71,80,86,87,95,102,107,110,116,117] hp0Cert_m36_47 = true := by
  unfold hp0Cert_m36_47
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m36_47_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m36_47_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m36_47_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m36_47_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m36_47_117 ?_
  rfl

def hp0Cert_m36_50 : List (List CertTree) :=
[[(P 0x5b4d4c49444241403f3e3d3a38),(B 0x5f56514542403f37363130 71 (P 0x58544f4733) (P 0x635b54524e4c3d3a33)),(P 0x5d80635e978f877f7e7a66656159524536),(B 0x7a64625c585147 57 D (B 0 65 D (K 0))),(B 0x5c56514542403f37363130 71 (P 0x66635e59544f3d33) (P 0x615b544e4c493d3a33)),(B 0x534d494241403d3a38 80 (P 0x54463f) (B 0x5d 87 (P 0x62) (B 0x7a62 65 D (B 0x3f 71 D (K 0)))))],[(B 0x8d656057514742363531302e2c2b27231f 65 D (B 0x3a 87 D (B 0x3f 57 (P 0x32) (B 0 80 (B 0x4946 95 D (K 0x3d)) (B 0x4946 95 (K 0x3d37) (K 0x3d37))))))],[(B 0x53453e3736 102 (B 0x4241403f33 95 D (P 0x624d)) D),(P 0x625453444241403e3a36333231),(B 0x29251e1c16 102 (P 0x61605e54534f4c47443d36353331302e18) D)],[(B 0x524c47453d3b 95 (B 0x62 65 (P 0x40) (B 0 71 (B 0 87 D (B 0 66 D (B 0 102 (X 0 (LeafCert.inLossNotExtra [44] [(65,[(-44,-1)])] [65] [[(44,1),(51,1),(65,2),(72,1),(86,1)]])) D))) (P 0x5e))) (P 0x624d)),(P 0x655c5a443f3e3b383631302c2b28272322),(B 0x6150473b302c2b2723221a 65 (P 0x4c403d37281f) (P 0x52494038363431281f)),(B 0x3e302927221c1a 102 (P 0x241e) D)],[(B 0x825351473e3d 102 (P 0x6254) D),(B 0x978f896665615e4f403d 57 (P 0x3a) (P 0x7a635a)),(P 0x887164625f5c5150403f3d3c),(P 0x887164625f5c5150403f3d3c),(B 0x40 65 (P 0x4e4d463f) D),(B 0x6f60514b363331302d2b 71 (P 0x5e5452452e) (B 0x6354453d 57 (P 0x4c) (B 0 80 D (B 0 87 D (P 0x5c5b4e))))),(B 0x3f947d57353331302b 57 (P 0x38) (P 0x6058504e4944)),(P 0x6253514d4b413e3d),(B 0x514b3b33302c2b 102 (B 0x3e968e5c5a 107 (P 0x3a) (P 0x31)) D)]]

theorem checkHp0_m36_50 : checkHp0Cert (-36) 0x30484080c100860204800000000000 50 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [57,65,66,71,80,86,87,95,102,107,110,116,117] hp0Cert_m36_50 = true := by rfl

def hp0Cert_m36_57 : List (List CertTree) :=
[[(P 0x53),(P 0x62)],[(B 0x534f 65 (P 0x4c49) (P 0x5b49))],[(P 0x65615a4f),(P 0x58),(P 0x4b4a4742413e),(B 0x625d53473e3834322e2b29 65 (P 0x605c4d) D),(P 0x534e4947423f3e3d),(B 0x8d5350443e383532312f2b291f 86 (P 0x567f7165625e5a) (P 0x6b65625c569181605f5e))],[(P 0x53524744),(P 0x524746444241),(P 0x524746444241),(P 0x4947443d3b3a),(P 0x5b54473f3d3b37343332),(P 0x7c574f49474441403d3b38373432312f),(B 0x81535247413e 66 D (P 0x5646))],[(P 0x53514c4744),(P 0x655a4c),(P 0x4c47),(P 0x51504c4544),(B 0x53514b 95 (P 0x5d) (P 0x624d)),(P 0x5a514b47443a)]]

theorem checkHp0_m36_57 : checkHp0Cert (-36) 0x30484080c100860204800000000000 57 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [65,66,71,80,86,87,95,102,107,110,116,117] hp0Cert_m36_57 = true := by rfl

def hp0Cert_m36_65 : List (List CertTree) :=
[[(B 0x756f666560403f3736 86 (P 0x4b3d) (B 0x898880615e52 87 (P 0x5142) (P 0x5842))),(B 0x7264625f5b5a5854504e3e3c3a 86 D (K 0)),(P 0x544b4a413f3d3a3833),(B 0x716a65625f5854504e3e3c3a 86 (P 0x4b46) (K 0x46)),(B 0x53504d494241403a3834332f2d2b 86 (P 0x544f4c31) (B 0x4f4c46453d36 87 (P 0x5d4e) (B 0x6462 80 (P 0x30) (X 0 (LeafCert.neither [44,14] [(50,[(-58,-1)])] [44,14] [[(44,1),(50,1),(74,1),(80,1),(81,1),(87,1)],[(14,1),(50,-1),(51,1),(74,-1),(81,-1),(87,-1),(110,1),(117,1)]] 0x8304000004100000000000 1 [(-58,-3)])))))],[(B 0x65605747454441403f3a3635312e 80 D (B 0x49 87 D (B 0x4e 86 D (B 0 95 (K 0x4c46) (K 0x4c46)))))],[(B 0x62615a534b4441403e 102 (P 0x423f) D),(P 0x625352494544424140),(B 0x7e6261534441403e3d 102 (P 0x4e3f) D)],[(B 0x8e5647463f3e3b383736312c2b28 86 (P 0x7661605e5b4d4c) (P 0x7c6085614f)),(B 0x604e3f3b38373631 86 (P 0x735e5c564d42) (B 0x8e655f5a4f4942 71 (P 0x4b) (B 0x5c 95 D (B 0 87 (K 0x453e) (K 0x453e))))),(B 0x57473b3a3837312c 102 (B 0x78655c52493f36342d 86 D (B 0x4f 87 D (B 0x45 95 D (K 0)))) D),(B 0x6253473e3b382c2b 102 (P 0x332d) D)],[(P 0x665d5a5452514e453f2e2d2b),(P 0x8d84827a6561605956514b3f3d),(P 0x4e),(P 0x4e),(B 0x605f5a514b46453f3d 86 (P 0x5654) (P 0x544e4c)),(P 0x5a5851504944),(B 0x5a52513f 66 D (P 0x624d4c44413e)),(B 0x7f51473f3e3b3a38 86 D (B 0x5a4b 107 (P 0x4940) (P 0x654e40)))]]

theorem checkHp0_m36_65 : checkHp0Cert (-36) 0x30484080c100860204800000000000 65 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [66,71,80,86,87,95,102,107,110,116,117] hp0Cert_m36_65 = true := by rfl

def hp0Cert_m36_66 : List (List CertTree) :=
[[],[],[],[]]

theorem checkHp0_m36_66 : checkHp0Cert (-36) 0x30484080c100860204800000000000 66 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [71,80,86,87,95,102,107,110,116,117] hp0Cert_m36_66 = true := by rfl

def hp0Cert_m36_71 : List (List CertTree) :=
[[(P 0x61857f7c766f66604e47463e3d3c3a33),(P 0x4341),(P 0x4341),(P 0x716253524f4d41403f)],[(P 0x626160534b)],[(P 0x44403f3e3c3b3837),(B 0x6253524b473e3d3c3b38 86 (P 0x4c) (P 0x82646140))],[(B 0x885a584f4e403f3d 87 (P 0x43) (P 0x52514c)),(B 0x4f4e 87 (P 0x4d) (P 0x5c)),(P 0x62534f4d41403f3d),(P 0x5a4f4e4d47)]]

theorem checkHp0_m36_71 : checkHp0Cert (-36) 0x30484080c100860204800000000000 71 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [80,86,87,95,102,107,110,116,117] hp0Cert_m36_71 = true := by rfl

def hp0Cert_m36_80 : List (List CertTree) :=
[[(B 0x8d8270605c5a59564f4e4b4a423c3a 95 D (B 0x61 87 D (X 0x5b (LeafCert.inLossNotExtra [59] [(65,[(-37,1)])] [65] [[(59,1),(65,2),(71,1),(81,1),(87,1)]])))),(K 0x6463625d5a58504f4e3e3c3a38),(P 0x5d53504f4e3f3c3a38)],[(B 0x6f6560 87 D (B 0x56 95 D (B 0x58 86 D (K 0x4f))))],[(B 0x65625e5a5352 102 (P 0x4e) D),(P 0x5d545352514f4d4c464544),(P 0x5c5453524f),(B 0x61413e3c3a32 102 (P 0x62605c534e36) D)],[(P 0x625d7a5e514e4b4945403f),(P 0x5d5a514e4d),(P 0x5f5d5c5b54514f4e4b49),(P 0x5a585150),(P 0x53514e4d)]]

theorem checkHp0_m36_80 : checkHp0Cert (-36) 0x30484080c100860204800000000000 80 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [86,87,95,102,107,110,116,117] hp0Cert_m36_80 = true := by rfl

def hp0Cert_m36_86 : List (List CertTree) :=
[[(P 0x645e5d5c38),(K 0x62615e5d504f4d4c4b494642403f)],[(P 0x65615e5a56),(P 0x5f5e5a564d4c4744)],[(P 0x655a5352),(P 0x5c5a58),(P 0x615e5a533d)],[(P 0x655e504f),(P 0x494746403e),(P 0x44),(P 0x494746403e),(B 0x82625e56524d4b47 95 D (P 0x58))],[(P 0x645c514f4e4d),(P 0x615d53514f4e4b494542),(B 0x5a54514f4e 87 (P 0x5c5b) (P 0x4d)),(B 0x514f4e4d 95 D (P 0x6554))]]

theorem checkHp0_m36_86 : checkHp0Cert (-36) 0x30484080c100860204800000000000 86 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [87,95,102,107,110,116,117] hp0Cert_m36_86 = true := by rfl

def hp0Cert_m36_87 : List (List CertTree) :=
[[],[(P 0x5f5c3f3e)],[(P 0x615e5653403d)],[(P 0x53),(K 0x645c5b5a5652504f),(B 0x6152504f494743 102 D D),(P 0x585653)],[(P 0x5c5a),(P 0x5a),(P 0x655a51504e)]]

theorem checkHp0_m36_87 : checkHp0Cert (-36) 0x30484080c100860204800000000000 87 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [95,102,107,110,116,117] hp0Cert_m36_87 = true := by rfl

def hp0Cert_m36_95 : List (List CertTree) :=
[[],[(K 0x635f5e)],[(P 0x45),(P 0x615e5d5c4941)],[(P 0x62615e5d5c54)],[(P 0x5d),(P 0x4d)]]

theorem checkHp0_m36_95 : checkHp0Cert (-36) 0x30484080c100860204800000000000 95 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [102,107,110,116,117] hp0Cert_m36_95 = true := by rfl

def hp0Cert_m36_102 : List (List CertTree) :=
[[],[(P 0x6562614b49)],[(B 0x656173605f5756 110 D (K 0)),(P 0x4e4d)],[(B 0x5f 107 (P 0x60) (P 0x65))]]

theorem checkHp0_m36_102 : checkHp0Cert (-36) 0x30484080c100860204800000000000 102 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [107,110,116,117] hp0Cert_m36_102 = true := by rfl

def hp0Cert_m36_107 : List (List CertTree) :=
[]

theorem checkHp0_m36_107 : checkHp0Cert (-36) 0x30484080c100860204800000000000 107 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [110,116,117] hp0Cert_m36_107 = true := by rfl

def hp0Cert_m36_110 : List (List CertTree) :=
[]

theorem checkHp0_m36_110 : checkHp0Cert (-36) 0x30484080c100860204800000000000 110 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [116,117] hp0Cert_m36_110 = true := by rfl

def hp0Cert_m36_116 : List (List CertTree) :=
[]

theorem checkHp0_m36_116 : checkHp0Cert (-36) 0x30484080c100860204800000000000 116 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [117] hp0Cert_m36_116 = true := by rfl

def hp0Cert_m36_117 : List (List CertTree) :=
[]

theorem checkHp0_m36_117 : checkHp0Cert (-36) 0x30484080c100860204800000000000 117 (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) [] hp0Cert_m36_117 = true := by rfl

def treeCert_m36 : List (List (List CertTree)) := [hp0Cert_m36_47,hp0Cert_m36_50,hp0Cert_m36_57,hp0Cert_m36_65,hp0Cert_m36_66,hp0Cert_m36_71,hp0Cert_m36_80,hp0Cert_m36_86,hp0Cert_m36_87,hp0Cert_m36_95,hp0Cert_m36_102,hp0Cert_m36_107,hp0Cert_m36_110,hp0Cert_m36_116,hp0Cert_m36_117]

theorem checkTree_m36 : checkForSCert (-36) (inExtraK0 (-36)) (inExtra (-36)) (inLoss (-36)) treeCert_m36 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-36 : Int))) = 0x30484080c100860204800000000000 := by rfl
  have hA : (Nat.land 0x30484080c100860204800000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x30484080c100860204800000000000 = [47,50,57,65,66,71,80,86,87,95,102,107,110,116,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m36
  refine checkForSCertLoop_cons checkHp0_m36_47 ?_
  refine checkForSCertLoop_cons checkHp0_m36_50 ?_
  refine checkForSCertLoop_cons checkHp0_m36_57 ?_
  refine checkForSCertLoop_cons checkHp0_m36_65 ?_
  refine checkForSCertLoop_cons checkHp0_m36_66 ?_
  refine checkForSCertLoop_cons checkHp0_m36_71 ?_
  refine checkForSCertLoop_cons checkHp0_m36_80 ?_
  refine checkForSCertLoop_cons checkHp0_m36_86 ?_
  refine checkForSCertLoop_cons checkHp0_m36_87 ?_
  refine checkForSCertLoop_cons checkHp0_m36_95 ?_
  refine checkForSCertLoop_cons checkHp0_m36_102 ?_
  refine checkForSCertLoop_cons checkHp0_m36_107 ?_
  refine checkForSCertLoop_cons checkHp0_m36_110 ?_
  refine checkForSCertLoop_cons checkHp0_m36_116 ?_
  refine checkForSCertLoop_cons checkHp0_m36_117 ?_
  rfl

def hp0Cert_m34_39 : List (List CertTree) :=
[[(P 0x5e5d)],[(P 0x6766616055524f4e4c)],[(P 0x64615b524c49484643),(P 0x5854514c4846)],[(B 0x66645e5b54886761524f433d3a373634 60 (P 0x3f) (P 0x3c)),(P 0x4e3f3d),(P 0x52514f),(P 0x5b58524b)],[(P 0x524f4c43),(P 0x5b5a4e4c4b494543),(P 0x524f4c494543),(P 0x5b58524c49464543),(B 0x6754524c4337 81 (P 0x484645) (P 0x8b7872636139))],[(P 0x605e5b584f4c4946433d3c3a3431302e2d),(B 0x675d4c423f3d3c34 81 (P 0x484636) (B 0x855b5836 66 (P 0x39) (K 0x45))),(B 0x61544846423d3c 60 (P 0x4b43) D),(B 0x67423f3d3c34 81 (B 0x588570614636 66 (P 0x39) (X 0 LeafCert.inExtraK0)) (P 0x4b484636)),(B 0x4c3f3c3634 51 (P 0x5b584946433a) (B 0x4b454239 81 (P 0x5446) (P 0x5a5146)))],[(B 0x5d3d3c3736 81 (P 0x484645) (P 0x615b4945)),(P 0x453d3c),(B 0x5d3c3736 81 (P 0x4c494645) (P 0x84605b584945)),(B 0x3d373631302e 66 (P 0x48453c3a39) (B 0x3a 81 (P 0x4645) (B 0 84 (B 0x4b9c614c 60 (B 0 99 (X 0 LeafCert.inExtraK0) (P 0x4233)) (B 0 99 (P 0x4233) (P 0x5142))) (B 0x614c 99 (P 0x8e7e66) (B 0 60 (P 0x4233) (P 0x605a52514b34))))))]]

theorem checkHp0_m34_39 : checkHp0Cert (-34) 0x1000208001200041008008000000000 39 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [51,60,66,81,84,99,105,120] hp0Cert_m34_39 = true := by rfl

def hp1Cert_m34_51_60 : List CertTree :=
[]

theorem checkHp1_m34_51_60 : checkKAll (-34) (77) 51 60 (Nat.land 0x1000208001200041008008000000000 (rangeMask 51 60)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (-34))))) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) hp1Cert_m34_51_60 = true := by rfl

def hp1Cert_m34_51_66 : List CertTree :=
[(P 0x5d5b)]

theorem checkHp1_m34_51_66 : checkKAll (-34) (83) 51 66 (Nat.land 0x1000208001200041008008000000000 (rangeMask 51 66)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 66)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 66)) (-34))))) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) hp1Cert_m34_51_66 = true := by rfl

def hp1Cert_m34_51_81 : List CertTree :=
[(P 0x645d5a585452514f4b49483f3d3c3a3634)]

theorem checkHp1_m34_51_81 : checkKAll (-34) (98) 51 81 (Nat.land 0x1000208001200041008008000000000 (rangeMask 51 81)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 81)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 81)) (-34))))) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) hp1Cert_m34_51_81 = true := by rfl

def hp1Cert_m34_51_84 : List CertTree :=
[(B 0x5d4f4b403d3a34 66 (X 0x64605e5b5a5855514948453c39 LeafCert.inExtraK0) (K 0x63605e5b5a54524c494845423c39)),(P 0x5e5b58524f4c45433c3a),(B 0x614f4542403f 60 (P 0x7f7e7667665d5b4b46) (P 0x7c726a67605b4b4643))]

theorem checkHp1_m34_51_84 : checkKAll (-34) (101) 51 84 (Nat.land 0x1000208001200041008008000000000 (rangeMask 51 84)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (-34))))) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) hp1Cert_m34_51_84 = true := by rfl

def hp1Cert_m34_51_99 : List CertTree :=
[(B 0x5d403c362e2b 81 (P 0x878163935a5248977866544b46423f) (B 0x937866614f464533 66 (B 0x8867605452 84 (P 0x5a554c42) (P 0x434230)) (B 0x9c5b545239 84 (X 0x4b4830 LeafCert.inExtraK0) (P 0x5e514b48)))),(B 0x6766554843403a3934 81 (P 0x5b54453f3d) (X 0x636054514f4c453d33 (LeafCert.neither [29,11] [] [29,11] [[(29,1),(39,1),(44,1),(54,1),(77,1),(87,1)],[(11,1),(26,1),(57,1),(59,1),(72,1),(105,1)]] 0x200008021000a40108024000800 1 []))),(P 0x5b5a5449484645403f393634),(B 0x9384665a554843403a393634 81 (X 0x9d816145 LeafCert.inExtraK0) (P 0x5b54514f453f33))]

theorem checkHp1_m34_51_99 : checkKAll (-34) (116) 51 99 (Nat.land 0x1000208001200041008008000000000 (rangeMask 51 99)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (-34))))) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) hp1Cert_m34_51_99 = true := by rfl

def hp1Cert_m34_51_105 : List CertTree :=
[(B 0x9381645d5249403f3a3734302e2b251f 66 (P 0x5e5824) (B 0x583c39 84 (P 0x63605e5a422a) (P 0x5e48422a))),(B 0x5b8a815549403d3c3a 81 (P 0x4b) (P 0x67616051)),(P 0x5b5854524f494643403634302e2b),(B 0x49403f3a393634211f1c 81 (P 0x5a545248423c) (B 0x5e584693816652 60 (P 0x4b3c) (P 0x613c)))]

theorem checkHp1_m34_51_105 : checkKAll (-34) (122) 51 105 (Nat.land 0x1000208001200041008008000000000 (rangeMask 51 105)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (-34))))) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) hp1Cert_m34_51_105 = true := by rfl

def hp1Cert_m34_51_120 : List CertTree :=
[(B 0x4e3c2d2a282421 99 (B 0x9d4539362b 84 (P 0x605d5b5a544f4b484240) (B 0x64484399815d5b5440 66 D (B 0x5e 81 (P 0x51) (P 0x5a)))) (B 0x2b 84 (B 0x6442a0978d5d5b544b454033 81 (P 0x3d3a34) (P 0x6761)) (B 0x5d5b54403a 81 (P 0x4f4c483734) (P 0xa09d998d8785635a4f)))),(B 0x55524e4b3c3a39373330 81 (P 0x5a5851) (P 0x5851)),(P 0x463f),(P 0x544b4845403d3c39),(B 0x5d4e4b453c3936332d 66 (P 0x6054514f4842) (P 0x604f48422e)),(B 0x55524e4b3c3a39373330 81 (P 0x5a5851) (P 0x5851))]

theorem checkHp1_m34_51_120 : checkKAll (-34) (137) 51 120 (Nat.land 0x1000208001200041008008000000000 (rangeMask 51 120)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (-34))))) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) hp1Cert_m34_51_120 = true := by rfl

def hp0Cert_m34_51 : List (List CertTree) := [hp1Cert_m34_51_60,hp1Cert_m34_51_66,hp1Cert_m34_51_81,hp1Cert_m34_51_84,hp1Cert_m34_51_99,hp1Cert_m34_51_105,hp1Cert_m34_51_120]

theorem checkHp0_m34_51 : checkHp0Cert (-34) 0x1000208001200041008008000000000 51 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [60,66,81,84,99,105,120] hp0Cert_m34_51 = true := by
  unfold hp0Cert_m34_51
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m34_51_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m34_51_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m34_51_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m34_51_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m34_51_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m34_51_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m34_51_120 ?_
  rfl

def hp0Cert_m34_60 : List (List CertTree) :=
[[],[(P 0x6461605e5d5b5a555452514f4b494645423d3c)],[(K 0x887c786664605b5a52514f4c4b494643423d3c3a3937363433),(P 0x605a5188756764635d544e4b4643423d3c3a37)],[(B 0x5d46433d3c3a 81 (P 0x61605e5a52514b4845) (P 0x5e51888785676654524f45)),(P 0x61605e5b52514f4c4b48),(P 0x63587f678a878481645d5a554b43)],[(B 0x8e4b48463f 84 (P 0x5e5a5551) (B 0x63607f6758498d66 81 (P 0x4c) (P 0x4f))),(P 0x523634),(P 0x523634),(P 0x67668784817e644b4846433f)],[(B 0x463d3a3734302e2b2a2825 84 (P 0x646354524c483c36) (B 0x524c 99 (B 0x664f39 81 (B 0x5448 105 (K 0x49423c33) (P 0x43423c2d)) (P 0x5b45)) (P 0x766f66635e4f4839))),(P 0x8566605e5a514e4846453d3c3a),(P 0x5d5a544f4e4b4842403c3a),(P 0x8566605e5a514e4846453d3c3a),(B 0x5d554e463a34302e 84 (P 0x4c36) (B 0 81 (P 0x4b8d8767615452) (B 0 99 (P 0x5b5a58524845) (X 0x946761605a4b4933 LeafCert.inExtraK0))))]]

theorem checkHp0_m34_60 : checkHp0Cert (-34) 0x1000208001200041008008000000000 60 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [66,81,84,99,105,120] hp0Cert_m34_60 = true := by rfl

def hp0Cert_m34_66 : List (List CertTree) :=
[[(K 0x5e5b7f7867666154524b49484645433f3d3a3936)],[(K 0x87817f757066615854524b4843423f3634),(X 0x84817f70615b5854524b49484543423f3634 (LeafCert.neither [57,21] [(39,[(-60,1)])] [57,21] [[(39,1),(57,1),(59,1),(72,1),(77,1),(92,1)],[(21,1),(39,1),(54,1),(77,1),(95,1),(110,1)]] 0x100021000a00008000000000 1 [(-60,-4)]))],[(P 0x5d5a524c4b494642),(P 0x5e5b55514f4c4b4948464342403f3d3c3a39),(B 0x63607f7667645d4b48423f3c39332e2d 81 (P 0x6661524934) (P 0x464334))],[(B 0x877f6758524e423d3c3a3734 99 D (P 0x4f4b39)),(P 0x5887665b5a544e4c4b48),(P 0x615e5d5b524f4c45423d3c3a),(P 0x61604f8758518e67524e3d3c3a3734)]]

theorem checkHp0_m34_66 : checkHp0Cert (-34) 0x1000208001200041008008000000000 66 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [81,84,99,105,120] hp0Cert_m34_66 = true := by rfl

def hp0Cert_m34_81 : List (List CertTree) :=
[[],[(K 0x7267666361605d5452514f4542403f3d3a3937)],[(P 0x64635d5a5855545251),(P 0x605e5b5a)],[(P 0x727066646354514f4e4b4842403f3d3c3a),(P 0x4f4e),(B 0x8778667f67615d524e4b43 99 D (P 0x48))]]

theorem checkHp0_m34_81 : checkHp0Cert (-34) 0x1000208001200041008008000000000 81 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [84,99,105,120] hp0Cert_m34_81 = true := by rfl

def hp0Cert_m34_84 : List (List CertTree) :=
[[],[(P 0x5e5d5b5a58555452514f4c4b494643403f)],[(P 0x585452514f4e4c4b494846),(P 0x585452514f4e4c4b4946)]]

theorem checkHp0_m34_84 : checkHp0Cert (-34) 0x1000208001200041008008000000000 84 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [99,105,120] hp0Cert_m34_84 = true := by rfl

def hp0Cert_m34_99 : List (List CertTree) :=
[[],[(P 0x5e5d5b5a5852514f4e4c4b)]]

theorem checkHp0_m34_99 : checkHp0Cert (-34) 0x1000208001200041008008000000000 99 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [105,120] hp0Cert_m34_99 = true := by rfl

def hp0Cert_m34_105 : List (List CertTree) :=
[[]]

theorem checkHp0_m34_105 : checkHp0Cert (-34) 0x1000208001200041008008000000000 105 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [120] hp0Cert_m34_105 = true := by rfl

def hp0Cert_m34_120 : List (List CertTree) :=
[]

theorem checkHp0_m34_120 : checkHp0Cert (-34) 0x1000208001200041008008000000000 120 (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) [] hp0Cert_m34_120 = true := by rfl

def treeCert_m34 : List (List (List CertTree)) := [hp0Cert_m34_39,hp0Cert_m34_51,hp0Cert_m34_60,hp0Cert_m34_66,hp0Cert_m34_81,hp0Cert_m34_84,hp0Cert_m34_99,hp0Cert_m34_105,hp0Cert_m34_120]

theorem checkTree_m34 : checkForSCert (-34) (inExtraK0 (-34)) (inExtra (-34)) (inLoss (-34)) treeCert_m34 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-34 : Int))) = 0x1000208001200041008008000000000 := by rfl
  have hA : (Nat.land 0x1000208001200041008008000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1000208001200041008008000000000 = [39,51,60,66,81,84,99,105,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m34
  refine checkForSCertLoop_cons checkHp0_m34_39 ?_
  refine checkForSCertLoop_cons checkHp0_m34_51 ?_
  refine checkForSCertLoop_cons checkHp0_m34_60 ?_
  refine checkForSCertLoop_cons checkHp0_m34_66 ?_
  refine checkForSCertLoop_cons checkHp0_m34_81 ?_
  refine checkForSCertLoop_cons checkHp0_m34_84 ?_
  refine checkForSCertLoop_cons checkHp0_m34_99 ?_
  refine checkForSCertLoop_cons checkHp0_m34_105 ?_
  refine checkForSCertLoop_cons checkHp0_m34_120 ?_
  rfl

def hp1Cert_m33_35_84 : List CertTree :=
[(B 0x6662403c3a34 65 (P 0x46) (P 0x5249)),(B 0x684e46403f3a 59 (P 0x4342) (B 0x8c605b55514f42 50 D (B 0 54 D (B 0 65 D (K 0))))),(B 0x49403a 47 (P 0x6765544f4e3f) (B 0x4f453f 59 (P 0x5a514b43) (B 0x7d7c645e5b43 54 (P 0x67) (B 0x4c 65 D (P 0x48))))),(P 0x5c5a524c4b494543),(B 0x4e4645403f3a 50 D (B 0x57514c39 59 (P 0x5c5a43) (P 0x5d4f4342))),(B 0x3f9766624a413433 54 (P 0x57534c) (B 0x53 72 (P 0x5756) (B 0x7165 50 (P 0x4039) (B 0x574c4539 47 D (B 0x36 59 (P 0x4342) (B 0x42 65 D (K 0))))))),(B 0x665047453e3430 72 (P 0x57555391563f36) (B 0x5f3f36 77 D (B 0x624f49403a31 44 (P 0x4e3c37) (B 0x3733 59 (P 0x4342) (B 0x42 50 D (B 0 54 D (B 0 65 D (K 0))))))))]

theorem checkHp1_m33_35_84 : checkKAll (-33) (86) 35 84 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 84)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_84 = true := by rfl

def hp1Cert_m33_35_87 : List CertTree :=
[(P 0x514e)]

theorem checkHp1_m33_35_87 : checkKAll (-33) (89) 35 87 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 87)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_87 = true := by rfl

def hp1Cert_m33_35_92 : List CertTree :=
[(P 0x5c575654534f45443b3936),(P 0x62564f48443b3934)]

theorem checkHp1_m33_35_92 : checkKAll (-33) (94) 35 92 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 92)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_92 = true := by rfl

def hp1Cert_m33_35_99 : List CertTree :=
[(B 0x312d2b25 72 (P 0x65409d59504b) (B 0 47 (B 0x6251484645423d3c36 65 (P 0x5652) (P 0x5452)) (B 0x4e 87 (B 0x9d6e685d403c3027 84 (B 0x5f54453f36 80 D (P 0x572e)) (P 0x645f54453f36)) (P 0x6463625e5d544b45403c363027)))),(B 0x683f3a3734302b 59 (P 0x4333) (B 0x554e4633 72 (P 0x5d5642) (B 0x5142 50 D (B 0x6040 65 (P 0x39) (P 0x4f49))))),(B 0x342b 65 (B 0x66524d 77 (P 0x827d634a3a31) (B 0x6356544531 72 (P 0x65514940) (B 0x40 59 (P 0x4b433c) (P 0x8f73644f4c)))) (B 0x9b575448453d39 59 (P 0x4b433c) (P 0x8f73644f915c43))),(P 0x413a373430),(B 0x975a534b3c34 50 (P 0x43) (P 0x43)),(P 0x4f494845),(P 0x91746559503f),(B 0x974a4134 54 (P 0x4d4844) (B 0x5348 72 (P 0x92918c65625f5636) (B 0x7a5f36 50 (P 0x8c625440) (P 0x605e4c4240)))),(B 0x895c50473a373430 59 (P 0x43) (B 0x608f6455494633 50 D (P 0x5b))),(B 0x66342b 65 (B 0x64918f8254524d48453d39 47 D (B 0 59 (P 0x3c) (B 0 72 (P 0x3f) (B 0 77 (P 0x3a) (B 0 54 (B 0 80 (X 0 LeafCert.inExtraK0) (P 0x37)) (B 0 80 (P 0x37) (P 0x46))))))) (B 0 47 (B 0x5b83646260483f3d3a302e 59 (P 0x33) (P 0x42)) (B 0x30 59 (B 0x625f5d43429e9765645a4b3c 54 (P 0x605c) (P 0x3d)) (B 0x43 72 (P 0x4f4642403f3633) (B 0x6051493a9e8f64634f4036 54 (P 0x5b4c3d) (P 0x673d)))))),(B 0x68554e3f3734302b 59 (P 0x43) (B 0x33 50 D (B 0 72 D (B 0x634240 84 (P 0x6d66362a) (P 0x82655754362a))))),(B 0x82564c4845443b3632312e 72 (B 0x59504b 87 D (P 0x3f)) (P 0x665750))]

theorem checkHp1_m33_35_99 : checkKAll (-33) (101) 35 99 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 99)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_99 = true := by rfl

def hp1Cert_m33_35_105 : List CertTree :=
[(B 0x4b4845423f393330 50 (P 0x57545134) (P 0x5d5a5491665134)),(P 0x5a5754514e4b4845423c3936),(B 0x4b312b 84 (B 0x3a30 65 (P 0x61564f49453f) (B 0x7f5639 80 (P 0x665f5034) (P 0x484334))) D),(P 0x4e4241403f3d3c3a31),(B 0x403f3c3a31 77 (P 0x6f655e53464137) (B 0x8f65544537 59 (P 0x3d33) (P 0x5146))),(P 0x8268594e4b403c312e),(P 0x44423b3a),(B 0x2b25 50 (P 0x605d5a5754514b4845423f3c39302d) (B 0x2a 65 (P 0x9289634d4539) (B 0 80 (P 0x634845423c3a36343127) (B 0x48 44 (P 0x605d5a575452514b45423f33302d) (B 0x4b3424 47 (B 0x31 87 (P 0x6460978e7c5d594e3c2d) (B 0x51403c2d 54 (P 0x6763605d4e433a) (P 0x6460978e7c5a4e))) (P 0x665d5145423f3c3631302e2d27))))))]

theorem checkHp1_m33_35_105 : checkKAll (-33) (107) 35 105 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 105)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_105 = true := by rfl

def hp1Cert_m33_35_107 : List CertTree :=
[(B 0x4839352c2a 84 (P 0x847d665c57454436) D),(B 0x564847403935342c 84 (P 0x454436) D),(B 0x564f4844403d39352e2c 84 (P 0x4533) D),(P 0x4842),(P 0x4d47454440393635),(P 0x564e4741403f393534),(B 0x564f484744403d3935342e2c 84 (P 0x4533) D),(B 0x48454436352c2a27 44 (P 0x3c342d25) (B 0x2e25 72 (B 0x918a594b41 87 D (P 0x3f)) (P 0x75665741))),(P 0x4744)]

theorem checkHp1_m33_35_107 : checkKAll (-33) (109) 35 107 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 107)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_107 = true := by rfl

def hp1Cert_m33_35_110 : List CertTree :=
[(B 0x2d2920 54 (P 0x47423e392f2a23) (B 0x3e32 72 (P 0x504d4b4a444135) (B 0 47 (B 0x5346444139312a28 92 (P 0x5e372e) (B 0x403d372e 50 D (P 0x61432b))) (B 0x4e40311c 84 (P 0x39a9a76556534d4441) (B 0x4d 99 (B 0x665d5c45361b 50 (P 0x2a251f) (P 0x342a1f)) D))))),(B 0x3129252420 84 (B 0x84662a 72 (P 0x454441403f3635) (B 0x9f5c5750454136 87 (P 0x3c33) (B 0x514644403f33 59 (P 0x4f28) (B 0x28 50 D (B 0 54 D (B 0 65 D (B 0 92 (P 0x22) (K 0)))))))) D),(B 0x40393433312b29252420 54 (P 0x48423e3823) (B 0x4f4d3e32 84 (P 0x4544413f2a) D)),(P 0x484240),(B 0x85645d44433e3937343332312b29 84 (P 0x4d452a) D),(B 0x5c544d4c4544403f3937343332312b 80 D (B 0x57 65 D (B 0 72 (P 0x35) (K 0)))),(P 0x5344403e3d3c3937),(P 0x5e4f4c4844413d3a39),(B 0x313029252420 54 (P 0x23) (B 0x3e32 72 (P 0x35) (B 0 92 (P 0x22) (B 0 80 (B 0x71625f5c5546401c 84 (P 0x4d454136) (P 0x665d5b574136)) (B 0 87 (B 0x6866635f5d5344 84 (P 0x41) (B 0x5c545045 50 (P 0x4c) (P 0x1f))) (P 0x815f5344)))))),(B 0x41322b 54 (P 0x38) (P 0x75605a4d4b443e)),(B 0x35292420 54 (P 0x4d44403e382f) (B 0x473e 105 (P 0x3f2d2a21) (B 0x392a 84 (P 0x53a68d7a665c564d) (B 0x56 99 (P 0x4541403027) D))))]

theorem checkHp1_m33_35_110 : checkKAll (-33) (112) 35 110 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 110)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_110 = true := by rfl

def t_m33_35_119_0 : CertTree := (B 0x4a35312920191712 72 (P 0x59563b2c) (B 0x59 105 (P 0x423f3b15) (B 0x4e4b 54 (P 0x47441a) (B 0x44 87 (P 0x68633b) (B 0x53 84 (P 0x575438) (B 0x62 99 (P 0x48451b) D))))))
theorem ct_m33_35_119_0 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 44 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_119_0 = true := by rfl
def t_m33_35_119_1 : CertTree := (B 0x4a3529201917 72 (P 0x5b5544403b3938312c) (B 0x59 54 (P 0x41403b32311a) (B 0 99 (P 0x42409e968c48471b) (B 0x1b 84 (B 0x663836 87 (P 0x3f3b3931) (B 0x7a655f515045443f3b 44 D (B 0x602b1c 59 (P 0x221f) (B 0x1f 77 D (P 0x5b31))))) D))))
theorem ct_m33_35_119_1 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 47 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_119_1 = true := by rfl
def t_m33_35_119_2 : CertTree := (B 0x483938312a22 99 (P 0x817572664f4a3bb1635754452421) (B 0x24 84 (B 0x5433 54 (P 0x4032302f2320) (P 0x4f4d4a423e3b2920)) D))
theorem ct_m33_35_119_2 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 50 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_119_2 = true := by rfl
def t_m33_35_119_3 : CertTree := (B 0x39312f2e2a242322 44 D (B 0x53413529 72 (P 0x3c32) (P 0x4e44423332)))
theorem ct_m33_35_119_3 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 54 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_119_3 = true := by rfl
def t_m33_35_119_4 : CertTree := (B 0x5a4a453929242220 84 (P 0x382a) D)
theorem ct_m33_35_119_4 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 59 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_119_4 = true := by rfl
def t_m33_35_119_5 : CertTree := (B 0x4a483b393831 84 (P 0x423e33) D)
theorem ct_m33_35_119_5 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 65 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_119_5 = true := by rfl
def t_m33_35_119_6 : CertTree := (P 0x4a45423b393830)
theorem ct_m33_35_119_6 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 84 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_119_6 = true := by rfl
def t_m33_35_119_7 : CertTree := (B 0x4a392924 84 (B 0x664d3e382a 47 (P 0x8d6557473a) (P 0x4140)) D)
theorem ct_m33_35_119_7 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 92 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_119_7 = true := by rfl
def t_m33_35_119_8 : CertTree := (B 0x4a292120 59 (P 0x8a5a3c22) (B 0x1f 80 (P 0x7861471c) (B 0x61 87 (B 0x9c683f3c3b30 47 (B 0x34a6978f624e 72 (P 0x2c) (B 0x5d36 44 D (B 0 65 (P 0x25) (B 0 77 D (B 0 84 (P 0x2a) (B 0 92 (P 0x22) (K 0))))))) (P 0x27)) (B 0x48a7a0998c473b 72 (P 0x6359534b4435) (P 0x595735)))))
theorem ct_m33_35_119_8 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 99 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_119_8 = true := by rfl
def t_m33_35_119_9 : CertTree := (B 0x593831221f1e 44 (P 0x332d) (B 0x4b3529 87 (P 0x4e44413c3b2d20) (B 0x533c2d 59 (P 0x25) (B 0x8d5a42 54 (P 0x3d2f2e20) (B 0x6260513b2e20 47 (P 0x27) (B 0 77 (P 0x45) (B 0 84 (P 0x3e) (B 0 99 (P 0x21) D))))))))
theorem ct_m33_35_119_9 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 105 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_119_9 = true := by rfl
def t_m33_35_119_10 : CertTree := (B 0x4a3529201917 72 (P 0x5d5944403b3938312c) (B 0x59 54 (P 0x41403b32311a) (B 0 105 (P 0x3c3b2d15) (B 0 50 (B 0x403b393831 44 (P 0x2e) (B 0x34 59 (P 0x3d37) (P 0x524f43))) (B 0 44 (B 0x4441393124 65 (B 0x2b 92 (P 0x221f) (B 0x5540 59 (P 0x3d37281c) (P 0x9d524f))) (P 0x9d82554940b525)) (B 0x442b281c 65 (B 0x403d3b3834312e25 92 D (B 0x3a 59 D (B 0 77 (P 0x55) (B 0 80 D (B 0 84 (P 0x42) (B 0 99 (P 0x33) D)))))) (B 0x39 59 (P 0x8e5a5352403722) (B 0xb25243 80 (P 0x61553a) (B 0x553a34 84 (P 0x382a) (P 0x5e2a))))))))))
theorem ct_m33_35_119_10 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 107 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_119_10 = true := by rfl
def t_m33_35_119_11 : CertTree := (B 0x4a31292420191712 54 (P 0x46443b1a) (B 0x3e 50 (P 0x43403b16) (B 0 72 (P 0x46433b2c) (B 0 105 (P 0x423f3b15) (B 0 107 (P 0x46) (B 0 99 (P 0x554847301b) (B 0x391b 84 (B 0x665c504d45382a 92 (P 0x9165564c3f1f) (P 0x4622)) D)))))))
theorem ct_m33_35_119_11 : checkOneKTree (-33) (121) 35 119 0x804a08109121020844900800000000 0x800000000000000000000800000000 0x104a01908325860a4c908164224820 110 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_119_11 = true := by rfl
def hp1Cert_m33_35_119 : List CertTree := [t_m33_35_119_0,t_m33_35_119_1,t_m33_35_119_2,t_m33_35_119_3,t_m33_35_119_4,t_m33_35_119_5,t_m33_35_119_6,t_m33_35_119_7,t_m33_35_119_8,t_m33_35_119_9,t_m33_35_119_10,t_m33_35_119_11]

theorem checkHp1_m33_35_119 : checkKAll (-33) (121) 35 119 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 119)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_119 = true := by
  have hPc : (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 119)) = 0x804a08109121020844900800000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) = 0x800000000000000000000800000000 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 119)) (-33))))) = 0x104a01908325860a4c908164224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m33_35_119
  refine checkKAll_of_dirs (cs1 := [t_m33_35_119_6,t_m33_35_119_7,t_m33_35_119_8,t_m33_35_119_9,t_m33_35_119_10,t_m33_35_119_11]) (aBits := [44,47,50,54,59,65,72]) (bBits := [80,84,87,92,99,105,107,110]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m33_35_119_0 ?_; refine checkKDirList_cons_tree ct_m33_35_119_1 ?_; refine checkKDirList_cons_tree ct_m33_35_119_2 ?_; refine checkKDirList_cons_tree ct_m33_35_119_3 ?_; refine checkKDirList_cons_tree ct_m33_35_119_4 ?_; refine checkKDirList_cons_tree ct_m33_35_119_5 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m33_35_119_6 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m33_35_119_7 ?_; refine checkKDirList_cons_tree ct_m33_35_119_8 ?_; refine checkKDirList_cons_tree ct_m33_35_119_9 ?_; refine checkKDirList_cons_tree ct_m33_35_119_10 ?_; refine checkKDirList_cons_tree ct_m33_35_119_11 ?_; rfl

def t_m33_35_120_0 : CertTree := (B 0x3c16 47 (B 0x6831241e 50 D (B 0x39 105 D (B 0x4521 59 D (B 0x2a 84 (P 0x3f3634) (P 0x615751463f))))) (B 0x3112 107 (B 0x39a99e4e40352c241e13 54 (P 0x524341322f) (P 0x7b5a47)) (B 0 92 (B 0x4e3328b33b2422 72 (B 0xa35e595551504b4a48392a 50 D (P 0x61)) (P 0x37)) (B 0 72 (B 0xb28359534b4a4035 110 (P 0x3733281e1c10) (P 0xb39a50342b281c)) (B 0x4e4b40 59 (P 0x646054453a302bb5b0ac5e4f) (B 0x5e 105 (P 0x3733302b2a1e1c) (P 0x544839a7a69e8c807c64604228211e)))))))
theorem ct_m33_35_120_0 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 44 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_0 = true := by rfl
def t_m33_35_120_1 : CertTree := (B 0x681c16 54 (P 0x3832312519) (B 0x3425 107 (P 0x5a47413f352b281f13) (B 0x281f 92 (B 0x6556503a312e2b221e 72 (P 0x4b402d) (P 0x4b37)) (B 0x2e 72 (P 0x97915f5956504e4b2d2b) (B 0x4e3a2b 105 (B 0x806152917c645a4b3c2d21 50 D (P 0x15)) (B 0x2d 50 (P 0x15) (B 0x4021 59 (B 0x615d514f4b3f 65 (P 0x24) (P 0xb38f5e55)) (B 0x54a79a4f4b1e 65 (P 0x7664555139) (P 0x675539)))))))))
theorem ct_m33_35_120_1 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 47 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_1 = true := by rfl
def t_m33_35_120_2 : CertTree := (B 0x4e3c3a312d2b 59 D (B 0x5133 65 (P 0x61565239) (P 0x5239)))
theorem ct_m33_35_120_2 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 50 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_2 = true := by rfl
def t_m33_35_120_3 : CertTree := (P 0x413c3a3832312d2b28)
theorem ct_m33_35_120_3 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 54 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_3 = true := by rfl
def t_m33_35_120_4 : CertTree := (B 0x4b3428251f 50 (P 0x453c3a392d2b21) (B 0x5a45392d21 80 (P 0x7361605c473f3a2e) (B 0x5c80614c3a332e 65 (P 0x483024) (P 0x8e8252))))
theorem ct_m33_35_120_4 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 59 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_4 = true := by rfl
def t_m33_35_120_5 : CertTree := (B 0x5639343331 50 (P 0x57523c3a) (P 0x57525149))
theorem ct_m33_35_120_5 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 65 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_5 = true := by rfl
def t_m33_35_120_6 : CertTree := (P 0x8c594b44403936342d)
theorem ct_m33_35_120_6 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 72 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_6 = true := by rfl
def t_m33_35_120_7 : CertTree := (P 0x4b4a453d3c3a3937343331)
theorem ct_m33_35_120_7 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 77 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_35_120_7 = true := by rfl
def t_m33_35_120_8 : CertTree := (P 0x4e48473f393734)
theorem ct_m33_35_120_8 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 80 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_8 = true := by rfl
def t_m33_35_120_9 : CertTree := (B 0x815c4e342d 50 (P 0x615e403f3c3a3937) (P 0x524c4939))
theorem ct_m33_35_120_9 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 84 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_9 = true := by rfl
def t_m33_35_120_10 : CertTree := (P 0x53504f4e343331)
theorem ct_m33_35_120_10 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 92 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_10 = true := by rfl
def t_m33_35_120_11 : CertTree := (B 0xb02827251f1c 72 (P 0x44403c3a362d2b) (B 0x4e2b 92 (P 0x53504f3a37343331221e) (B 0x3a 65 (P 0x3d3c393124) (B 0 80 (P 0xa39d955f5c5547) (B 0 77 (P 0x8b887462605f524f4a3c31) (B 0x489d5f4f45403130 50 (B 0x49463c392d 59 D (B 0 84 (K 0) (P 0x2a))) (P 0x9a5e49462d)))))))
theorem ct_m33_35_120_11 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 99 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_11 = true := by rfl
def t_m33_35_120_12 : CertTree := (B 0x4e3c3a312d2b 65 (B 0x9d565239 80 (P 0x43) (P 0x66)) (P 0x525139))
theorem ct_m33_35_120_12 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 105 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_12 = true := by rfl
def t_m33_35_120_13 : CertTree := (B 0x9e904e40352d2c2b28 50 D (P 0x5a473934))
theorem ct_m33_35_120_13 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 107 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_13 = true := by rfl
def t_m33_35_120_14 : CertTree := (B 0x2916 54 (P 0x38322f19) (B 0x3e3225 107 (P 0xa9a6a48d845a471f) (B 0 92 (P 0x37a6a463534d4441332e22) (B 0x53 72 (B 0x60504e3db2594b4a44413c352d 59 (P 0x342a) (P 0x5d42392a)) (B 0x44 80 (B 0x89514945a6978482756040311c12 50 (B 0 59 D (B 0 65 (P 0x39) (B 0 84 (P 0x3f) (B 0 99 (P 0x30) (B 0 105 (X 0 LeafCert.inExtraK0) (P 0x2a)))))) (P 0x34)) (B 0 105 (B 0x978f847562605a4b3c2d21 50 (P 0x514845341f) (P 0x2a15)) (B 0x84604b3c2d 47 (P 0x6534311c) (P 0x5749908f5c513a2b211c12))))))))
theorem ct_m33_35_120_14 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 110 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_14 = true := by rfl
def t_m33_35_120_15 : CertTree := (B 0x4a3b2920170d0c 72 (P 0x56534e4b3c3835312d2c) (B 0x35 50 (P 0x518f8d534e4b3c38312d2b211f1e16) (B 0 105 (P 0x534e4b3c38312d2b2a211f1e15) (B 0x2d21 107 (B 0x5a44 77 (P 0x99624e3c311c0f) (B 0x534e98623c31 54 (P 0x1a) (B 0x60 84 (P 0x3836) (P 0x5c42)))) (P 0x604e422bb3b2a7a099958d865a)))))
theorem ct_m33_35_120_15 : checkOneKTree (-33) (122) 35 120 0x1804a08109121020844900800000000 0x1000000000000000000000800000000 0x304a01904325860a4c908164224820 119 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_35_120_15 = true := by rfl
def hp1Cert_m33_35_120 : List CertTree := [t_m33_35_120_0,t_m33_35_120_1,t_m33_35_120_2,t_m33_35_120_3,t_m33_35_120_4,t_m33_35_120_5,t_m33_35_120_6,t_m33_35_120_7,t_m33_35_120_8,t_m33_35_120_9,t_m33_35_120_10,t_m33_35_120_11,t_m33_35_120_12,t_m33_35_120_13,t_m33_35_120_14,t_m33_35_120_15]

theorem checkHp1_m33_35_120 : checkKAll (-33) (122) 35 120 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 120)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_35_120 = true := by
  have hPc : (Nat.land 0x1804a08109121020844900800000000 (rangeMask 35 120)) = 0x1804a08109121020844900800000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000800000000 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 120)) (-33))))) = 0x304a01904325860a4c908164224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m33_35_120
  refine checkKAll_of_dirs (cs1 := [t_m33_35_120_8,t_m33_35_120_9,t_m33_35_120_10,t_m33_35_120_11,t_m33_35_120_12,t_m33_35_120_13,t_m33_35_120_14,t_m33_35_120_15]) (aBits := [44,47,50,54,59,65,72,77]) (bBits := [80,84,87,92,99,105,107,110,119]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m33_35_120_0 ?_; refine checkKDirList_cons_tree ct_m33_35_120_1 ?_; refine checkKDirList_cons_tree ct_m33_35_120_2 ?_; refine checkKDirList_cons_tree ct_m33_35_120_3 ?_; refine checkKDirList_cons_tree ct_m33_35_120_4 ?_; refine checkKDirList_cons_tree ct_m33_35_120_5 ?_; refine checkKDirList_cons_tree ct_m33_35_120_6 ?_; refine checkKDirList_cons_tree ct_m33_35_120_7 ?_; rfl
  · refine checkKDirList_cons_tree ct_m33_35_120_8 ?_; refine checkKDirList_cons_tree ct_m33_35_120_9 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m33_35_120_10 ?_; refine checkKDirList_cons_tree ct_m33_35_120_11 ?_; refine checkKDirList_cons_tree ct_m33_35_120_12 ?_; refine checkKDirList_cons_tree ct_m33_35_120_13 ?_; refine checkKDirList_cons_tree ct_m33_35_120_14 ?_; refine checkKDirList_cons_tree ct_m33_35_120_15 ?_; rfl

def hp0Cert_m33_35 : List (List CertTree) := [hp1Cert_m33_35_84,hp1Cert_m33_35_87,hp1Cert_m33_35_92,hp1Cert_m33_35_99,hp1Cert_m33_35_105,hp1Cert_m33_35_107,hp1Cert_m33_35_110,hp1Cert_m33_35_119,hp1Cert_m33_35_120]

theorem checkHp0_m33_35 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 35 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [44,47,50,54,59,65,72,77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_35 = true := by
  unfold hp0Cert_m33_35
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_35_120 ?_
  rfl

def hp1Cert_m33_44_84 : List CertTree :=
[(B 0x684b45423f 50 (P 0x645c4843) (P 0x6452494840)),(B 0x4b49 59 (P 0x51) (P 0x607c76645d)),(P 0x5d54524d474543),(P 0x5d575452514e4c4b494543),(P 0x827b73655f544e4b4543),(B 0x6250453e3c3a 72 (P 0x4b3f) (P 0x5f4e3f))]

theorem checkHp1_m33_44_84 : checkKAll (-33) (95) 44 84 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 84)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_84 = true := by rfl

def hp1Cert_m33_44_87 : List CertTree :=
[(B 0x635d 47 (B 0x66644e4843403f 59 D (B 0 65 (P 0x51) (B 0 72 D (X 0 LeafCert.inExtraK0)))) D),(P 0x918f82807c6c686361605d5c534b3f3c3734),(B 0x665e52 47 D D),(P 0x5e918f82807c656361605f5d59534b3f3c3734),(B 0x9d78685d453f3c373028 80 (P 0x494643403e2b) (B 0x6662 65 (B 0x5f5754524d3a 72 D (B 0x5e 50 D (B 0 59 D (X 0 LeafCert.inExtraK0)))) (B 0x7f636057553a 72 (P 0x544b) (B 0 59 (P 0x514b) (B 0x4b 50 (X 0x6148 LeafCert.inExtraK0) (X 0x6448 LeafCert.inExtraK0))))))]

theorem checkHp1_m33_44_87 : checkKAll (-33) (98) 44 87 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 87)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 87)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 87)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_87 = true := by rfl

def hp1Cert_m33_44_92 : List CertTree :=
[(B 0x503b 54 (P 0x5d524b474644413c) (B 0x4644 84 (B 0x5f 87 (B 0x68554e3f3c 65 (P 0x4c45) (B 0 72 D (B 0 50 (X 0x403d LeafCert.inExtraK0) (X 0x403d LeafCert.inExtraK0)))) (P 0x45423f3c)) D)),(B 0x40 84 (P 0x615d534b4543423f) D),(P 0x5f5d5453524b4543),(B 0x81786c68443c3b37 72 D (B 0x634b 84 (B 0x5f5445 80 (P 0x43) (B 0 50 (B 0x3d 65 D (X 0 LeafCert.inExtraK0)) (B 0x3d 65 (X 0x4c LeafCert.inExtraK0) (X 0x4c LeafCert.inExtraK0)))) D))]

theorem checkHp1_m33_44_92 : checkKAll (-33) (103) 44 92 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 92)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_92 = true := by rfl

def hp1Cert_m33_44_99 : List CertTree :=
[(B 0x4b3c37 72 (P 0x65857f7b726859514e) (B 0x514e 54 (P 0x8d66605d535247463e) (B 0 65 (P 0x5654524839) (B 0 92 (P 0x6361605d4f46443b) (B 0 50 (P 0x6463605d574f3a39) (P 0x6463605d5754483a39)))))),(B 0x4b3c 87 (P 0x60575551453f3d) (B 0x5145 92 (P 0x615d534943403b) (B 0x4943403a 59 (P 0x645d) (P 0x615d)))),(P 0x5d53524b494745433e383634302f2d2827),(P 0x676370655d57514b4543423d3c3a3634),(P 0x46945d837166565551453c3a3934),(P 0x514f4e4c4b49483f3d3a3937),(B 0x64625c503c3a34 72 (P 0x4a4036) (P 0x65635d4e3736)),(P 0x857f7270655c514e4b4543423d3c3a3634),(B 0x7874683c342b28 72 (P 0x8b80635f565553504e4b40) (B 0x6340 59 (B 0x8c8273676564616052514b 65 (P 0x39) (P 0x30)) (B 0x826f65614b 65 (P 0x54524948453d30) (P 0x9e8867645e51483d30)))),(P 0x637f645d53514b45433c3b322d)]

theorem checkHp1_m33_44_99 : checkKAll (-33) (110) 44 99 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 99)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_99 = true := by rfl

def hp1Cert_m33_44_105 : List CertTree :=
[(B 0x4e4b31302d2a 59 (P 0x6c66605d57545145429e9b5a463c) (B 0x5a46 87 (P 0x53514542403633) (B 0x9d7068 65 (P 0x6560454342403736) (B 0x52 84 (P 0x50484542) (B 0x6545 99 (B 0x36 92 (P 0x574944403a) (B 0x5d43403a 50 (P 0x6751) (P 0x4933))) D))))),(B 0x4e4b3934 59 (P 0x5a575146423f3c3a) (B 0x825a3d 84 (P 0x70655c5448) D)),(P 0x605c8e5a53524d4b47413f38),(P 0x528e807560534e4b463f3c),(P 0x56554e4d4b3f),(P 0x4e4b47),(P 0x56554e4d4b3f),(B 0x8e685a5955544b45423f 80 (P 0x3e) (P 0x5049)),(P 0x5a504e4b443b),(B 0x4e4b453934 92 (P 0x5d5a433b3a) (P 0x605d579a8980644f3a))]

theorem checkHp1_m33_44_105 : checkKAll (-33) (116) 44 105 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 105)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_105 = true := by rfl

def hp1Cert_m33_44_107 : List CertTree :=
[(B 0x35312d231e19 72 (P 0x836c68594b4a442c) (B 0x4e442c 87 (P 0x59555453413c3b24) (B 0x3c24 54 (P 0x383733321a) (B 0x41 84 (P 0x50453f2a) (B 0x45 99 (P 0x36333018) D))))),(B 0x483935312d2a28231c1b 84 (P 0x49443f3a3427) (B 0x54 99 (P 0x45363018) D)),(P 0x4b),(B 0x4b443c3735312e2d2823 84 (P 0x454027) D),(B 0x483c35312e2d28 84 (P 0x3f27) D),(B 0x78685d3c35312e28 59 D (P 0x534f474241403b37)),(B 0x4b443c3735312d2823 84 (P 0x454027) D)]

theorem checkHp1_m33_44_107 : checkKAll (-33) (118) 44 107 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 107)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_107 = true := by rfl

def hp1Cert_m33_44_110 : List CertTree :=
[(B 0x31201e19 105 (P 0x625a4e4b46413e342d2a2912) (B 0x2d 54 (P 0x5d5c534d4b47463e3c34322f2917) (B 0x463e32 92 (P 0x37342e291f1c) (B 0 99 (P 0x5c524b4341403c3a3433302918) (B 0 84 (B 0x5c40a866624d3635 87 (B 0x554e3f3c 59 D (B 0 65 (P 0x3a) (B 0 72 D (B 0 50 (X 0x2e2b LeafCert.inExtraK0) (X 0x2e2b LeafCert.inExtraK0))))) (P 0x42413f3c)) D))))),(B 0x2d 54 (P 0x635c534d4b433e3c3834322f) (B 0x3e32 99 (P 0x5c4b43413c39343330) (B 0x33 84 (B 0x5c4d48 87 (B 0x7868635d423c 72 D (B 0x625444 47 (P 0x2e) (B 0 59 D (B 0 65 D (B 0 80 (P 0x43) (B 0 92 D (X 0 LeafCert.inExtraK0))))))) (P 0x42413f3c)) D))),(P 0x5d528a5c534d4b433e3c3834),(B 0x5d4b3e3c322d20 84 (P 0x489c5c5041ac7065624d342a) D),(B 0x3e322d29 84 (B 0x825c524d484234332a 87 (B 0x655d3c 72 D (B 0x44 47 D (B 0 80 D (X 0 LeafCert.inExtraK0)))) (P 0x3f3c)) D),(P 0x5c54524d48423c3a34),(B 0x635b7d786851995d533e3c3b3a323025 84 (B 0x42 47 (P 0x3f) (B 0 72 D (B 0 80 (P 0x43) (X 0 LeafCert.inExtraK0)))) D),(B 0x5c533e34322d 80 (P 0x494037) (P 0x493c3a37)),(B 0x3e322d292420 47 (P 0x36341e1c) (B 0xac9b471c 84 (P 0x4e4b429d95905c4d) (B 0x665c 59 (P 0x3433) (P 0x343328)))),(B 0x4b 54 (P 0x75625a534d3f3e3832) (P 0x7562605a4d44413e32)),(B 0x2019 54 (P 0x3532312f2917) (B 0x3e32 99 (P 0xa147454036312918) (B 0x1b 84 (B 0x5c56474540a5a04d35 50 (P 0x48444239332e2b) (P 0x42332e2d2b)) D)))]

theorem checkHp1_m33_44_110 : checkKAll (-33) (121) 44 110 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 110)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_110 = true := by rfl

def hp1Cert_m33_44_119 : List CertTree :=
[(B 0x3c3b3836352d29 105 (P 0x454233) (B 0x42 59 (P 0x5e379d6146) (B 0x3734 54 (P 0x3e2f) (B 0 72 (P 0x5041) (B 0 84 (P 0x5c4d) (B 0 99 (P 0x4839) D)))))),(B 0x4a221b17 110 D (B 0x352919 105 (P 0x1e) (B 0x2e2d2a 72 (P 0x32) (B 0x4e4b 54 (P 0x1a) (B 0x534420 84 (P 0x38) (B 0 99 (P 0x24) D)))))),(B 0x615d524b44433d3c35312d29282220 80 (P 0x5e493734) (B 0x8562534937 65 D (B 0 72 (P 0x41) (B 0 84 (P 0x4d) (B 0 99 (P 0x39) D))))),(B 0x524b46423d3c3a35312d2928 80 (P 0x49) (P 0x4c49)),(P 0x4e48423d3c3b3a38),(P 0x473d3c35312d2928),(P 0x5352514b443d3b383735),(B 0x4a353129282220 92 (P 0x555344403d3b383734) (B 0x554e2d2b 72 (P 0x41403d3b37332c) (B 0x4440 87 (P 0x504f3d3c3b) (B 0x533b 65 (P 0x524f493d3a) (B 0x5e3d25 59 (P 0x34) (P 0x6452)))))),(B 0x4a2922201b 72 (P 0x5046422c) (B 0x594e35 107 (P 0x40) (B 0x311c 87 (P 0x54464430) (B 0x3b 54 (P 0x3e1a) (B 0x5344 59 (P 0x6443281f) (B 0x281f 65 (P 0x675eac463a2e) (B 0x8562463a2e25 92 (P 0x492b) (P 0x6449))))))))]

theorem checkHp1_m33_44_119 : checkKAll (-33) (130) 44 119 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 119)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_119 = true := by rfl

def t_m33_44_120_0 : CertTree := (B 0x683c3127241e1b 50 (P 0x4b9794928f8c6154484039211f) (B 0x544536211c 59 (P 0x4b42403d) (B 0x34 84 (P 0x726f6c6650433f) (B 0x51433f 107 (P 0x5a40352b) (P 0x64402b)))))
theorem ct_m33_44_120_0 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 47 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_44_120_0 = true := by rfl
def t_m33_44_120_1 : CertTree := (B 0x4e3c24 59 (P 0x63544b4842403330) (B 0 105 (P 0x464342403d373330) (B 0x4840332a 107 (P 0x8e867d5a35) (B 0x2e28 99 (P 0x635754514f4b454236) (B 0x8f4f 65 (P 0x49433d3a30) (B 0x9d6057543a30 54 (P 0x614738) (B 0x63 80 (B 0x49 84 (P 0x43) (P 0x3f)) (P 0x6149))))))))
theorem ct_m33_44_120_1 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 50 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_44_120_1 = true := by rfl
def t_m33_44_120_2 : CertTree := (P 0x474644433e38373432302f2e23211f1b)
theorem ct_m33_44_120_2 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 54 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_44_120_2 = true := by rfl
def t_m33_44_120_3 : CertTree := (B 0x5a4b3c3025211f 54 (P 0x8e65616052514d47383432) (B 0x51439d602e28 72 (P 0x403f3d32) (B 0x534e 84 (B 0x6542 80 (B 0x85615d5237 65 (P 0x39) (B 0 99 (K 0) (P 0x24))) (P 0x525037)) (P 0x67615d52946542))))
theorem ct_m33_44_120_3 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 59 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_44_120_3 = true := by rfl
def t_m33_44_120_4 : CertTree := (B 0x4e3c393028 54 (P 0x75665f52514d484738342e25) (B 0x3d2e 59 (P 0x524f494846433a342b25) (P 0x52488b866055514d49423425)))
theorem ct_m33_44_120_4 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 65 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_44_120_4 = true := by rfl
def t_m33_44_120_5 : CertTree := (P 0x4b42403c3a)
theorem ct_m33_44_120_5 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 72 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_44_120_5 = true := by rfl
def t_m33_44_120_6 : CertTree := (B 0x609762504e3e3c34 59 (P 0x37) (P 0x7f614342))
theorem ct_m33_44_120_6 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 80 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) false t_m33_44_120_6 = true := by rfl
def t_m33_44_120_7 : CertTree := (B 0x65609762504e3e3c34 59 (P 0x37) (P 0x524342))
theorem ct_m33_44_120_7 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 84 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_44_120_7 = true := by rfl
def t_m33_44_120_8 : CertTree := (P 0x4b42403c3a)
theorem ct_m33_44_120_8 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 92 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_44_120_8 = true := by rfl
def t_m33_44_120_9 : CertTree := (B 0x4e453c393028 59 (P 0x5d4f494846433a342b25) (B 0x5d4d4b49423425 54 (P 0x382e) (P 0x463d2e)))
theorem ct_m33_44_120_9 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 99 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_44_120_9 = true := by rfl
def t_m33_44_120_10 : CertTree := (B 0x9a8f8e8b62605a514e4b3c34302d25211f 54 (P 0x473d) (P 0x523d))
theorem ct_m33_44_120_10 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 105 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_44_120_10 = true := by rfl
def t_m33_44_120_11 : CertTree := (P 0x5a56554fa38a4e4842403c35343331)
theorem ct_m33_44_120_11 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 107 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_44_120_11 = true := by rfl
def t_m33_44_120_12 : CertTree := (B 0x3e3c3225211f1b 72 (P 0x594e4a4135) (B 0 107 (P 0x5a514f48464442414033312e28) (B 0x534e44 84 (P 0x746556504d41) (B 0x4d 92 (P 0x4f43403d3a37342e2b28) (B 0x4b 105 (B 0x8f7a5c565134302d 59 (B 0 65 (P 0x43) (B 0 80 (B 0 99 (P 0x39) (X 0 LeafCert.inExtraK0)) (P 0x48))) (P 0x33)) (P 0x579d978f756051))))))
theorem ct_m33_44_120_12 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 110 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_44_120_12 = true := by rfl
def t_m33_44_120_13 : CertTree := (B 0x4a3c221b17 50 (P 0x2a2915) (B 0x3b292016 47 (P 0x363527) (B 0x12 59 (P 0x605344439c9a99835a4b301f) (B 0x1f 72 (P 0x504b43424138373533302c) (B 0x35 92 (P 0x54534b43383734302b) (B 0x534b 54 (P 0x2f281a) (B 0 80 (P 0x75706462605e4934) (B 0x34 107 (P 0x5e554944424031281c) (B 0x5a4f4e4330281c 105 (B 0x4233 65 D (B 0x49 84 (P 0x4d) (B 0 99 (P 0x39) (B 0 110 (P 0x2e) (K 0))))) (P 0x60423d33))))))))))
theorem ct_m33_44_120_13 : checkOneKTree (-33) (131) 44 120 0x1804a08109121020844900000000000 0x1000000000000000000100000000000 0x304a01904325860a4c808964224000 119 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) true t_m33_44_120_13 = true := by rfl
def hp1Cert_m33_44_120 : List CertTree := [t_m33_44_120_0,t_m33_44_120_1,t_m33_44_120_2,t_m33_44_120_3,t_m33_44_120_4,t_m33_44_120_5,t_m33_44_120_6,t_m33_44_120_7,t_m33_44_120_8,t_m33_44_120_9,t_m33_44_120_10,t_m33_44_120_11,t_m33_44_120_12,t_m33_44_120_13]

theorem checkHp1_m33_44_120 : checkKAll (-33) (131) 44 120 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 120)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_44_120 = true := by
  have hPc : (Nat.land 0x1804a08109121020844900800000000 (rangeMask 44 120)) = 0x1804a08109121020844900000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) = 0x1000000000000000000100000000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (-33))))) = 0x304a01904325860a4c808964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m33_44_120
  refine checkKAll_of_dirs (cs1 := [t_m33_44_120_7,t_m33_44_120_8,t_m33_44_120_9,t_m33_44_120_10,t_m33_44_120_11,t_m33_44_120_12,t_m33_44_120_13]) (aBits := [47,50,54,59,65,72,77,80]) (bBits := [84,87,92,99,105,107,110,119]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m33_44_120_0 ?_; refine checkKDirList_cons_tree ct_m33_44_120_1 ?_; refine checkKDirList_cons_tree ct_m33_44_120_2 ?_; refine checkKDirList_cons_tree ct_m33_44_120_3 ?_; refine checkKDirList_cons_tree ct_m33_44_120_4 ?_; refine checkKDirList_cons_tree ct_m33_44_120_5 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m33_44_120_6 ?_; rfl
  · refine checkKDirList_cons_tree ct_m33_44_120_7 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m33_44_120_8 ?_; refine checkKDirList_cons_tree ct_m33_44_120_9 ?_; refine checkKDirList_cons_tree ct_m33_44_120_10 ?_; refine checkKDirList_cons_tree ct_m33_44_120_11 ?_; refine checkKDirList_cons_tree ct_m33_44_120_12 ?_; refine checkKDirList_cons_tree ct_m33_44_120_13 ?_; rfl

def hp0Cert_m33_44 : List (List CertTree) := [hp1Cert_m33_44_84,hp1Cert_m33_44_87,hp1Cert_m33_44_92,hp1Cert_m33_44_99,hp1Cert_m33_44_105,hp1Cert_m33_44_107,hp1Cert_m33_44_110,hp1Cert_m33_44_119,hp1Cert_m33_44_120]

theorem checkHp0_m33_44 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 44 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [47,50,54,59,65,72,77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_44 = true := by
  unfold hp0Cert_m33_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_44_120 ?_
  rfl

def hp1Cert_m33_47_84 : List CertTree :=
[(B 0x75683f34302b 54 (P 0x88827f7c76706664624d474441) (B 0x66 77 (P 0x60534f4e46452e) (B 0x624537 59 (P 0x857f7d6561605a46) (B 0x61 65 (P 0x8863605f5b554c4843423a39) (P 0x6463605b524f4e4843423a39))))),(P 0x605b55534e4d484443403f3e3d3a),(B 0x8065615d524e464543 54 (P 0x574f) (P 0x5b4f)),(P 0x8064635f5e5756524d484543),(P 0x828076645f5d4e464543),(P 0x6055837d6664625c534a4645403f3d3a)]

theorem checkHp1_m33_47_84 : checkKAll (-33) (98) 47 84 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 84)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 84)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_84 = true := by rfl

def hp1Cert_m33_47_87 : List CertTree :=
[(B 0x6861605a554e4b3f37 50 D D),(P 0x4d),(P 0x827d7b6c68635d595553504e4645423f3c37),(B 0x685f5d5346413f3c37 50 (P 0x34) D),(B 0x8e8c6662544842403f3d3c 77 (P 0x5349) (B 0x4c49 59 (P 0x4b) (B 0x5b 72 D (B 0x5e 65 D (X 0 LeafCert.inExtraK0)))))]

theorem checkHp1_m33_47_87 : checkKAll (-33) (101) 47 87 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 87)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 87)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_87 = true := by rfl

def hp1Cert_m33_47_92 : List CertTree :=
[(B 0x918161433b 54 (P 0x604e494644413f) (B 0x4644 84 (B 0x5f48 72 (P 0x675d5653) (B 0x5e5653 87 (B 0x423f 65 (P 0x4c) (B 0 77 D (X 0 LeafCert.inExtraK0))) (P 0x423f))) D)),(P 0x6055504e494746),(P 0x72665c4d484544403f3d3b363231),(B 0x7d6850464440 72 D (B 0x65564e 84 (B 0x45 65 D (B 0 77 D (X 0 LeafCert.inExtraK0))) D))]

theorem checkHp1_m33_47_92 : checkKAll (-33) (106) 47 92 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 92)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 92)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 92)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_92 = true := by rfl

def hp1Cert_m33_47_99 : List CertTree :=
[(B 0x57393634 59 (P 0x61605a4643403f3a) (B 0x4697926143 65 D (P 0x64))),(P 0x6362554e494644403f3e3a39),(B 0x97615a46433f3734 72 (P 0x4f4e40) (B 0x71655d40 77 (P 0x5f5e543d) (P 0x5e4f3d))),(B 0x6352514d483f3a 54 (P 0x64625f504e4744) (B 0x60726d66 72 (P 0x4b40) (P 0x4240))),(P 0x594b484644),(P 0x57544e4845413f),(B 0x573f3a 54 (P 0x4f4c8c6362554d474437) (B 0x817c665c 59 (P 0x5e5d5a4e) (B 0x4e 72 (P 0x59564240) (B 0x64514240 77 (B 0x675b544c45 65 D (X 0 LeafCert.inExtraK0)) (P 0x605b4c453d))))),(B 0x683f3734 72 (B 0x5d554e4946444239 77 D (P 0x4c)) (B 0x634e46 77 (P 0x94827d655f5d5341) (B 0x9482655d5453 65 (P 0x4539) (B 0x674839 84 (P 0x36) (K 0x42))))),(B 0x945344403a39 65 (P 0x524f4842) (P 0x66605748))]

theorem checkHp1_m33_47_99 : checkKAll (-33) (113) 47 99 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 99)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 99)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_99 = true := by rfl

def hp1Cert_m33_47_105 : List CertTree :=
[(B 0x4b1c 92 (P 0x8d7361605d5a52515046433c3a221f) (B 0x2b28251f 77 (P 0x65625f4e4643403a9d534a31) (B 0x5431 54 (P 0x63626052494643403e3a19) (B 0x2e 87 (B 0x6374684e3c2d 65 (P 0x65646157453d3a36) (P 0x24)) (B 0x9a9791825a4e2d 84 (P 0x5c5b5545) (B 0x5145 65 (P 0x493c) (B 0x5b 99 (P 0x675d4c36) D))))))),(P 0x635c524b4643403e3a201c1b),(P 0x6761605d5a524643403d),(P 0x4e4b),(P 0x6766615d5c4b46433d3c3633312d2b2a28),(P 0x4e4b),(P 0x5a53524946444340),(B 0x4b46403a 65 (P 0x4f4e42) (P 0x615a574f48))]

theorem checkHp1_m33_47_105 : checkKAll (-33) (119) 47 105 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 105)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 105)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_105 = true := by rfl

def hp1Cert_m33_47_107 : List CertTree :=
[(B 0x2c231e1916 59 (P 0x4340393735343130251c) (B 0x37a6a18b6156474334281c 54 (P 0x323117) (B 0x41 72 (P 0x544f4844393129) (B 0 99 (P 0x333118) (B 0x36 84 (B 0x60515048352a 77 (P 0x4c312e) (B 0x5b312e 65 (P 0x39) (B 0x3a 87 (P 0x24) (B 0 92 D (X 0 LeafCert.inExtraK0))))) D))))),(P 0x544e4d4745),(B 0x61604b47463a352e2823 84 (P 0x4f42402a) D),(B 0x66524c474443403d3635312c 84 (P 0x4d49453f3e30) D),(P 0x605f5c574f4d49484744423f3e3a363531302c2b2a28),(P 0x7b7868624c47464541403b3a37352e2d2b28),(B 0x60474423 84 (P 0x4d483f3e3d363531302c2a) D),(P 0x6d66635b56544f484744403936353331),(P 0x4a2c23)]

theorem checkHp1_m33_47_107 : checkKAll (-33) (121) 47 107 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 107)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 107)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 107)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_107 = true := by rfl

def hp1Cert_m33_47_110 : List CertTree :=
[(B 0x31201e16 54 (P 0x665c534e4d46433f3e3a322f2e17) (B 0x3e32 105 (P 0x625c5a4d4b464443413a302d15) (B 0x46 99 (P 0x5c575543413f3a3633302e1b) (B 0 59 (P 0x645ba9a69a9888857d66615c5a4d4b3a34331c) (B 0x9a61332e1c 84 (B 0x66625c4d484336302a 87 (B 0x423f 65 (P 0x3d) (B 0x51 72 D (B 0 92 D (X 0 LeafCert.inExtraK0)))) (P 0x423f)) D))))),(B 0x558a5c54534e4d463f3e 59 (P 0x5b4937) (B 0x37 99 (B 0x36 65 D (P 0x48)) (P 0x6036))),(B 0x665a4b463e3230201e 84 (P 0x45908e7b7568624d4c362a) D),(B 0x61605349463e3d373230 84 (P 0x5b57514d36) D),(B 0x6c685d594e4a463e3730 84 (P 0x42) D),(B 0x65626057514e4d464542413f37 50 D (B 0 65 (P 0x48) (K 0))),(B 0x68635b5453463837333228 84 (B 0x5c45 50 (P 0x42) (B 0 65 D (B 0 72 D (X 0 LeafCert.inExtraK0)))) D),(B 0x92846155535249463e3d373230 50 D (P 0x40)),(B 0x463e323029 50 (P 0x39) (B 0x312b 59 (P 0x6661605e5c5a4b4334) (B 0x3728 84 (B 0x659b9266625c57554d4c 72 (P 0x35) (P 0x42)) (B 0x665c574c36 72 (P 0x35) (B 0x5d 87 (B 0x45443f33 65 D (B 0x6048 92 D (K 0))) (P 0x423f3d33)))))),(B 0x8b4b31 54 (P 0x605c5a544e4d3e32) (P 0x62605a4d44413e32)),(B 0x31201e16 54 (P 0x35322f2e17) (B 0x3e32 105 (P 0x33302d15) (B 0x6246 99 (P 0x3936332e1b) (B 0x47 84 (P 0x8c65605c564d48362e2a) D))))]

theorem checkHp1_m33_47_110 : checkKAll (-33) (124) 47 110 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 110)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_110 = true := by rfl

def hp1Cert_m33_47_119 : List CertTree :=
[(B 0x4a3b383629272220 72 (P 0x564b35) (B 0x5935 59 D (B 0x6143 87 (P 0x95946c68534e4544) (B 0x45 107 D (B 0x2b 110 (B 0x5e4f4c4625 65 (P 0x3d) (P 0x2e)) (P 0x462825)))))),(P 0x45),(B 0x6453514a44433a373534302e2b29282220 72 (P 0x2c) (P 0x674e40)),(B 0x4a2b29 59 (P 0x52504e49443a373534302e28) (B 0x573428 99 (P 0x817f66635448473027) (B 0x663027 84 (B 0x85605f5c52513f3836 77 D (B 0x62 72 (P 0x2c) (B 0 87 D (B 0 92 (X 0 LeafCert.inExtraK0) (P 0x2e))))) D))),(P 0x4b45403d3b3836),(P 0x51454341403f3d3b3a3837),(P 0x64635653524f4c4a45434037353430),(B 0x6661574a48302b29 59 (P 0x4e4947443a352e) (P 0x59544f9b969491855147)),(B 0x4a43373534302b29282220 92 D (B 0x3a2e 87 (P 0x3f3b) (P 0x8264533b))),(B 0x4a3e2922201e 72 (P 0x352c) (B 0x59 105 (P 0x2a2721) (B 0x46 87 (P 0x9e7f7d746f6c68534e45443f3c3b) (B 0x453b 59 (P 0x52a9855b519a9466615e534334) (B 0x614334 107 (P 0x4f41312b1f) (B 0x623d2b1f 99 (P 0x3027) (B 0 84 (B 0x655c513f3836 65 (B 0x25 92 (X 0 LeafCert.inExtraK0) (P 0x2e)) (P 0x5b25)) D)))))))]

theorem checkHp1_m33_47_119 : checkKAll (-33) (133) 47 119 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 119)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_119 = true := by rfl

def hp1Cert_m33_47_120 : List CertTree :=
[(B 0x5448403f39312724 59 (P 0x45422e2d2a) (B 0x34 84 (P 0xa34e4543) (B 0x45 99 (P 0x5c574e4233) (B 0x4f42 107 (P 0x5a47352e) (B 0x5e2e 92 (P 0x4b3d) (P 0x643d)))))),(P 0x201b),(B 0x9d685a4b3f2a28 105 (P 0x6261605d4e4542403c2d21) (B 0x97602d21 99 (B 0x615751463327 65 D (P 0x24)) (P 0x82615d5752514645403327))),(B 0x8c6134312d28 92 (P 0x44403f2e) (P 0x83645d4b403f)),(P 0x51504c464544403433312d),(P 0x494645403f3d),(P 0x52514c454342403f3d3c3a),(P 0x4b464544403f3d),(P 0x4b4292916152483433312d28),(B 0x614e4b43423c3433312d2b28 65 (P 0x3a) (P 0x67626051494024)),(P 0x5a4745403f363534312c28),(B 0x3e3229 105 (P 0x302d21) (B 0x453c2d21 107 (P 0x5a514746403f36312b) (B 0x31 72 (P 0x4e464441403d36352b) (B 0x443d2b 84 (P 0x9a625c4d4136) (P 0x5d91655342413736))))),(B 0xa8968768221b17 54 (P 0x1a19) (B 0x19 99 (P 0x4727) (B 0x4527 84 (B 0x663836 105 (P 0x21) (B 0x65604d332d 59 (P 0x534c4b46372a) (P 0x5a4b461e))) (P 0x5c483836))))]

theorem checkHp1_m33_47_120 : checkKAll (-33) (134) 47 120 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 47 120)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 120)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 120)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_47_120 = true := by rfl

def hp0Cert_m33_47 : List (List CertTree) := [hp1Cert_m33_47_84,hp1Cert_m33_47_87,hp1Cert_m33_47_92,hp1Cert_m33_47_99,hp1Cert_m33_47_105,hp1Cert_m33_47_107,hp1Cert_m33_47_110,hp1Cert_m33_47_119,hp1Cert_m33_47_120]

theorem checkHp0_m33_47 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 47 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [50,54,59,65,72,77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_47 = true := by
  unfold hp0Cert_m33_47
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_47_120 ?_
  rfl

def hp1Cert_m33_50_84 : List CertTree :=
[(P 0x6662553230),(B 0x8f655c5a4b453c3a34 65 (P 0x8e7d6361524d4939) (P 0x8e7064635b5352493d39)),(B 0x635e54524f4943403f3a 54 (P 0x89605755514c41) (K 0x605b5755514c463d)),(P 0x5e5d59514b484540),(B 0x5c4f4a48454140 54 (P 0x534d4c) (P 0x666563624c)),(B 0x6650473e3430 65 (P 0x5752483d39) (B 0x60423d39 77 (P 0x31) (P 0x63625b4645)))]

theorem checkHp1_m33_50_84 : checkKAll (-33) (101) 50 84 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 84)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_84 = true := by rfl

def hp1Cert_m33_50_87 : List CertTree :=
[(B 0x684e4845 72 D (B 0x54 65 D (B 0x5b 59 (P 0x4b) (B 0 80 (B 0x666050 77 (X 0 LeafCert.inExtraK0) (P 0x4c)) (B 0x666049 77 (P 0x4c) (X 0 LeafCert.inExtraK0))))))]

theorem checkHp1_m33_50_87 : checkKAll (-33) (104) 50 87 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 87)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 87)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 87)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_87 = true := by rfl

def hp1Cert_m33_50_92 : List CertTree :=
[(B 0x514d49 77 (P 0x53) (P 0x63)),(B 0x88805c534d484544403d3b3934 72 (P 0x5d5654) (P 0x5f5654)),(B 0x504e4443 72 D (B 0x6556 84 (B 0x5448 77 D (B 0x63 65 D (B 0 80 (P 0x49) (X 0 LeafCert.inExtraK0)))) D))]

theorem checkHp1_m33_50_92 : checkKAll (-33) (109) 50 92 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 92)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_92 = true := by rfl

def hp1Cert_m33_50_99 : List CertTree :=
[(B 0x4d46454341 59 (P 0x5e5a494240) (P 0x666055514942)),(B 0x5a4b362e2b 87 (P 0x5c554e4946454240372d) (B 0 80 (P 0x5549474642403f3e) (B 0x6157 77 (B 0x977f65635e5d53453d 72 (P 0x5649403c) (P 0x37)) (P 0x756665649e9d947f76746763605e5445)))),(B 0x5756544d4c4845403d3a3933 80 (P 0x46433f34) (P 0x616055514f4334)),(P 0x514e4c4a),(P 0x514e4c4a),(P 0x5755503f3e3d3936),(B 0x5756544d4c4845403d3a393633 80 (P 0x73626160514f4734) (P 0x55514f433f34)),(B 0x88807868635d554e4542 77 (P 0x65) (B 0 72 (B 0 65 (B 0 80 D (B 0 84 (X 0 LeafCert.inExtraK0) (P 0x48))) (P 0x60)) (P 0x4f))),(B 0x534443403d3b 87 (P 0x886351504e4542) (B 0x73657b7a6345 72 (B 0x50 77 D (P 0x4e)) (P 0x5d50)))]

theorem checkHp1_m33_50_99 : checkKAll (-33) (116) 50 99 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 99)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_99 = true := by rfl

def hp1Cert_m33_50_105 : List CertTree :=
[(B 0x4d4b413a3832 59 (P 0x5e52494743403f3c) (B 0x5a3c33 80 (P 0x7a676662615c5147) (P 0x63928e7f65615147))),(B 0x5d5a3f3c342d2b251f 65 (P 0x54524f48423d3a3924) (B 0x6057523d39 84 (P 0x615c432a) D)),(B 0x605a564b423d3a 84 (P 0x4c3f) D),(P 0x858166615e575554524b403f3d3c3a3937342d2b),(P 0x5352514e4b403d),(P 0x5a5650494644403d3a),(B 0x4b3f3a393634211f1c 77 (P 0x514f4e4a46) (B 0x54 92 (P 0x5a565043403d3c) (B 0x5d 87 (P 0x5351403c) (P 0x5f57888064635e4f40))))]

theorem checkHp1_m33_50_105 : checkKAll (-33) (122) 50 105 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 105)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 105)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 105)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_105 = true := by rfl

def hp1Cert_m33_50_107 : List CertTree :=
[(P 0x574f4d48474342),(B 0x4b473c342c2b252321 84 (B 0x655c4d352a 65 (P 0x22) (B 0x5b52463d39 77 (P 0x3a) (B 0x3a 72 D (B 0x675e51 87 (P 0x27) (B 0 80 (X 0x2e LeafCert.inExtraK0) (X 0x2e LeafCert.inExtraK0)))))) D),(B 0x655e57564f4c484744433d393534312e2c 84 (P 0x33) D),(P 0x7d71655d4f4e48474443),(B 0x80605c564d4743423e3534332c 77 (P 0x7e7664624f45) (B 0x4945 65 (P 0x5344403d39) (B 0x54443d39 80 (X 0x48312e LeafCert.inExtraK0) (X 0x48312e LeafCert.inExtraK0)))),(P 0x564f4e484743),(B 0x655e57564f4c484744433d393534312e2c 84 (P 0x33) D),(B 0x57474544393635 72 (B 0x59534f4a41 59 D (B 0 65 D (B 0 84 D (B 0x6642 77 (B 0 80 (B 0 87 D (B 0 92 D (K 0))) (P 0x46)) (P 0x4e))))) (P 0x75666341)),(P 0x4a2c2316)]

theorem checkHp1_m33_50_107 : checkKAll (-33) (124) 50 107 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 107)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 107)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 107)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_107 = true := by rfl

def hp1Cert_m33_50_110 : List CertTree :=
[(B 0x4d47463e3a34 92 (P 0x4c484440) (P 0x766340)),(B 0x5a4b3e322b2a292820 72 (P 0x504d4c4a444140372c) (B 0x403c37 99 (P 0x5c49908f8e5d473a3621) (B 0x5e5d3921 84 (P 0x56544830) D))),(B 0x5b534f4844413e3d3933322e2b2a29 80 (P 0x524634) (P 0x52464334)),(B 0x7d60464443 80 (P 0x5f49) (B 0x49 84 (P 0x6748) D)),(P 0x4d49),(B 0x635351464443 84 (B 0x48 80 (P 0x60) (X 0 LeafCert.inExtraK0)) D),(P 0x55534c4948444341403e3d393733322e2b2a29),(B 0x978f8e8b5547413e393633322e2b2a29 65 (P 0x3d) (P 0x726649)),(P 0x625c5a4d464443413f3e3a34),(B 0x48393533311c 54 (P 0x2f) (B 0x4f473e 84 (P 0x4d) (B 0x8b5b5654 59 (P 0x675e3734) (P 0x645e433734))))]

theorem checkHp1_m33_50_110 : checkKAll (-33) (127) 50 110 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 110)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_110 = true := by rfl

def hp1Cert_m33_50_119 : List CertTree :=
[(B 0x2f232221 107 (P 0x28) (B 0x413531 80 (P 0x3a) (B 0x59473a 84 (P 0x3e) (B 0x624c43 99 (P 0x30) D)))),(B 0x574f4a48403b393831 72 (P 0x3532) (B 0x59 59 (P 0x37) (B 0 80 (B 0xa35b4c433d 77 (P 0x5e) (B 0 84 (P 0x3e) (B 0 99 (P 0x30) D))) (P 0x615e524c433d)))),(P 0x574f48403b3938),(P 0x494843403b),(P 0x4f4a484340),(P 0x494843403b),(B 0x574f4a403b3938 84 (P 0x41) (B 0x8e6642 72 (B 0x5335 59 (P 0x3c) (B 0 77 (B 0 80 (P 0x3d) (B 0 87 D (B 0 92 (K 0) (P 0x3a)))) (P 0x4e))) (P 0x5035))),(B 0x60594b44403b3835312e2d 84 (P 0x3e) (B 0x62947e6551 99 (P 0x30) D)),(B 0x4a483b 65 (P 0x944f) (B 0x4f3d 59 (P 0x4943) (P 0x5243)))]

theorem checkHp1_m33_50_119 : checkKAll (-33) (136) 50 119 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 119)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_119 = true := by rfl

def hp1Cert_m33_50_120 : List CertTree :=
[(B 0x54a1805a4e4b48424039332d2a282421 77 (P 0x534631) (P 0x6353)),(B 0x60514e4842403c393730 80 (P 0x47) (P 0x3d)),(P 0x51504f4e4a4842403a39),(P 0x4c4a4842403c),(P 0x4742403f3e3d3c3937),(P 0x45),(P 0x4b484240),(B 0x4e4b4845423c3937362d 80 (P 0x473e) (B 0x47 65 (P 0x5751) (B 0x51 92 (P 0x3b) (B 0x5749 72 D (P 0x50))))),(B 0x60514e4842403c393730 80 (P 0x3d) (P 0x5d5752)),(P 0x5a56554f4e484742413a3934),(B 0x4842403e3c39342d 84 (P 0x43) (B 0x7e5d5b544d 72 (P 0x37) (P 0x605144))),(P 0x4844)]

theorem checkHp1_m33_50_120 : checkKAll (-33) (137) 50 120 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 50 120)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 120)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 120)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_50_120 = true := by rfl

def hp0Cert_m33_50 : List (List CertTree) := [hp1Cert_m33_50_84,hp1Cert_m33_50_87,hp1Cert_m33_50_92,hp1Cert_m33_50_99,hp1Cert_m33_50_105,hp1Cert_m33_50_107,hp1Cert_m33_50_110,hp1Cert_m33_50_119,hp1Cert_m33_50_120]

theorem checkHp0_m33_50 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 50 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [54,59,65,72,77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_50 = true := by
  unfold hp0Cert_m33_50
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_50_120 ?_
  rfl

def hp0Cert_m33_54 : List (List CertTree) :=
[[(P 0x625c5554),(P 0x5c),(P 0x605c5554)],[(P 0x625c55544d)],[(P 0x625c5a4d4947464544),(P 0x5c555149),(P 0x605c554d49474645)],[(P 0x948f807562605a4d44413f3e3c3837),(P 0x5c5a524b494743),(P 0x524d),(P 0x5a524d4947),(P 0x615c5a4d4b494743413f3e)],[(P 0x504d4b47),(P 0x5752),(P 0x51504f4d47413c3a3832312f2e2c),(P 0x5b),(B 0x56504d47413e3a3835312f2e2c 84 (B 0x7d635f5c5542 77 (P 0x37) (P 0x30)) D),(P 0x514f4d),(P 0x4b)],[(P 0x62615c5a524d494746433e3c3a38),(P 0x5f4d4847463e),(P 0x8063625e5d5653504c4b4744403e3d3a38322f2e),(P 0x4d),(P 0x4d),(P 0x8263625e5d5c5653504c4b4744403e3a38322f2e),(P 0x5f4d4847463e),(P 0x62615c5a524d494746433e3c3a38),(P 0x655f5c5a5653504d4744413e383532312f2b291f)],[(B 0x4b463b2f2a 105 (P 0x62605a59443f3c33) (B 0x3c33 110 D (B 0x5142352e29 84 (P 0x757065623e) (P 0x66645c433e)))),(B 0x59413d35 80 (P 0x3f3b3a) (P 0x8d855d47)),(P 0x4e4d4a49443d3c),(P 0x524d4c4847464441),(P 0x4a4947464441403d),(P 0x484442413d3935),(P 0x53524b494442413d3c3532312f),(P 0x5a59534d474644413e3b3a353432),(B 0x59534d4a4746443e3b3534322f 72 (P 0x625f5637) (P 0x5d553a37))]]

theorem checkHp0_m33_54 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 54 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [59,65,72,77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_54 = true := by rfl

def hp1Cert_m33_59_84 : List CertTree :=
[(B 0x8e64615c5a5752514c4b48463a393433 72 (P 0x62605d5655504436) (B 0x625d563d36 77 (P 0x31) (K 0x54423c))),(P 0x44433f3d3c3a37),(P 0x625b5a57545352514c4b4a413d3c),(B 0x66655a504b47423e3c 65 (P 0x55514839) (B 0x625f5d57555248463d 77 (P 0x3a) (B 0x45 72 D (K 0))))]

theorem checkHp1_m33_59_84 : checkKAll (-33) (110) 59 84 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 84)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_84 = true := by rfl

def hp1Cert_m33_59_87 : List CertTree :=
[(B 0x647f706865625a4e4b46 65 D (P 0x48))]

theorem checkHp1_m33_59_87 : checkKAll (-33) (113) 59 87 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 87)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 87)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 87)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_87 = true := by rfl

def hp1Cert_m33_59_99 : List CertTree :=
[(B 0x665a4b433d3c3a 72 (P 0x4f4c4940) (B 0x676463605d 80 (P 0x5246) (B 0x6146 84 (P 0x4842) (B 0x42 77 (P 0x53) (P 0x825b))))),(P 0x5a595652),(P 0x64626057534f4c4b4a),(P 0x615f5c5552504f4c4b494847),(P 0x67666563605d5a56514d4b43),(P 0x605d5a57554e4b)]

theorem checkHp1_m33_59_99 : checkKAll (-33) (125) 59 99 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 99)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_99 = true := by rfl

def hp1Cert_m33_59_105 : List CertTree :=
[(B 0x8f5a48463f 84 (P 0x706765605643) D),(P 0x977a645a5554535142413f3c34),(B 0x9a8f807c665c5a503e3c34 65 (P 0x39) D),(P 0x61579a8f807c665c5a56503f3e3c34),(P 0x978f8e746c68645a5955545351413f3c34),(P 0x6561605d5a4846433f)]

theorem checkHp1_m33_59_105 : checkKAll (-33) (131) 59 105 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 105)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 105)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_105 = true := by rfl

def hp1Cert_m33_59_107 : List CertTree :=
[(B 0x5a4b3c352b2a 72 (P 0x494644322c) (B 0x604443402c 80 (P 0x6d67666157555234) (P 0x76675e896463615752463a34))),(B 0x605d5a534442413c372e 77 (P 0x5c5551504a4631) (P 0x5c555251504a3d31)),(P 0x767365615f554b4746444341403c),(P 0x6155514f4b494746444241403d3c3a3734),(P 0x6354504f4c4b4746444342403d3c3a37363534),(P 0x3b3735),(P 0x4a4741403f3c342c2b2523211f)]

theorem checkHp1_m33_59_107 : checkKAll (-33) (133) 59 107 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 107)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 107)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 107)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_107 = true := by rfl

def hp1Cert_m33_59_110 : List CertTree :=
[(B 0x7c645a4d4b49433e3c3a373432 80 D (P 0x613d)),(B 0x838281676661605d5a59524d4a493e3c37342e2b2a 84 (P 0x35) D),(P 0x554d463e),(P 0x5c56504d4c4b49444342),(P 0x383734),(B 0x5c5a4b49433e3c3a3734 80 (P 0x46) (P 0x665f5752483d)),(P 0x7562605a4d44413e),(B 0x5a4b3e37322b2a2820 105 (P 0x3f3c21) (B 0x3c2e 80 (P 0x31) (B 0x7f6155 99 (P 0x454342414027) (B 0x4d413a34 84 (P 0x5043424035) D))))]

theorem checkHp1_m33_59_110 : checkKAll (-33) (136) 59 110 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 110)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 110)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 110)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_110 = true := by rfl

def hp1Cert_m33_59_119 : List CertTree :=
[(B 0x4a2a29 72 (P 0x2c) (B 0x594335 105 (P 0x2d) (B 0x5a 110 (P 0x523a372e28) (B 0x8d5d522e28 80 (B 0x9d7367533d3a 77 (P 0x37) (P 0x4946)) (P 0x61463a34))))),(P 0x82645a554a44433c3735),(P 0x4f4c4a4644433c3a3735),(P 0x534d4a49464443423e3c),(P 0x47433c393735),(B 0x5a514443423c3b383534 77 (P 0x57494637) (B 0x534637 80 (P 0x3a) (B 0x49 84 (P 0x3e) (B 0 99 (P 0x39) D)))),(P 0x3d3c3b383534),(B 0x534a433e3c37312e2a29 105 (P 0x2d) (B 0x5a5251 80 (P 0x463d) (P 0x64493d34)))]

theorem checkHp1_m33_59_119 : checkKAll (-33) (145) 59 119 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 119)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_119 = true := by rfl

def hp1Cert_m33_59_120 : List CertTree :=
[(B 0x4b2a25 105 (P 0x43a6a39e985a514e423f3c2d) (B 0x5a2d 110 (P 0x635c53514d493a3432302e) (B 0x2e28 72 (P 0x7d605d595352514a3a3432) (B 0 107 (P 0x44422c2b) (B 0x4e3d3a342b 77 (P 0x514f8e88635530) (P 0x6355514f4930)))))),(B 0x534b433a3431 84 (P 0x8166625c5449) (P 0x8885726257544237)),(B 0x7f7a61605e5d5c514b4847463d3a 72 (P 0x40) (P 0x815f4e)),(P 0x8f817f7b66625c4943413a38),(P 0x657a7461605e5c52514b4847463d3a),(B 0x8e80605a4e4b3c342e 77 (P 0x524846453a) (P 0x7f7b666246)),(B 0x5c5a534d4b433e3432302a29 105 (P 0x5142413c2d) (P 0x66908f512d)),(B 0x8e53449c9a99835a4b4a3b2a292120 105 (B 0x42 65 D (B 0 80 D (B 0x49 77 (P 0x45) (B 0 84 (P 0x4d) (B 0 99 (P 0x48) (B 0 107 (P 0x40) (B 0 110 (P 0x3d) (X 0 LeafCert.inExtraK0)))))))) (P 0x6042))]

theorem checkHp1_m33_59_120 : checkKAll (-33) (146) 59 120 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 59 120)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 120)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 120)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_59_120 = true := by rfl

def hp0Cert_m33_59 : List (List CertTree) := [hp1Cert_m33_59_84,hp1Cert_m33_59_87,hp1Cert_m33_59_99,hp1Cert_m33_59_105,hp1Cert_m33_59_107,hp1Cert_m33_59_110,hp1Cert_m33_59_119,hp1Cert_m33_59_120]

theorem checkHp0_m33_59 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 59 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [65,72,77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_59 = true := by
  unfold hp0Cert_m33_59
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_87 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_59_120 ?_
  rfl

def hp1Cert_m33_65_84 : List CertTree :=
[(P 0x60565452514e4c4a),(P 0x62605b575452514e4c4a),(B 0x7a6664605f55525150 72 (P 0x53) (P 0x63))]

theorem checkHp1_m33_65_84 : checkKAll (-33) (116) 65 84 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 84)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 84)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_84 = true := by rfl

def hp1Cert_m33_65_87 : List CertTree :=
[(B 0x5c575452514f4e362a 72 D (B 0 77 (P 0x635d) (B 0x5e5d 80 D (X 0 LeafCert.inExtraK0))))]

theorem checkHp1_m33_65_87 : checkKAll (-33) (119) 65 87 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 87)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 87)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 87)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_87 = true := by rfl

def hp1Cert_m33_65_92 : List CertTree :=
[(B 0x928364605d565352504f4c4b4a48403b3935 84 (P 0x54) D),(P 0x5f5c57565453524d4c484443),(B 0x86827f78684844403b39 72 D (B 0x6556 84 (B 0x57 77 D (B 0 80 D (X 0 LeafCert.inExtraK0))) D))]

theorem checkHp1_m33_65_92 : checkKAll (-33) (124) 65 92 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 92)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 92)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 92)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_92 = true := by rfl

def hp1Cert_m33_65_99 : List CertTree :=
[(B 0x64745e826663595653524c4b4a4845403d3934322e 84 (P 0x5c4d42) (P 0x4d42)),(B 0x66453d3c3934 72 (P 0x60565553524b4a41) (P 0x82736560528b7572635d5553514e41)),(B 0x608b898581807c726d66615c575243423e3d3934 72 (P 0x53) (P 0x63)),(B 0x648f89817c5f5c57524d433e3d3934 72 (P 0x534c) (P 0x6360514c37)),(B 0x805d55887f786866453d3c3934 72 D (B 0x82676563 80 D (P 0x60))),(B 0x6663534c4b4845403d3934322e 84 (P 0x3e) (P 0x4d42))]

theorem checkHp1_m33_65_99 : checkKAll (-33) (131) 65 99 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 99)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 99)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_99 = true := by rfl

def hp1Cert_m33_65_105 : List CertTree :=
[(P 0x5a574a4846423f),(P 0x57474642),(P 0x3b39),(P 0x5a565250),(B 0x605a4b48423f3c39332e2d 80 (P 0x7e726665635d5c57525134) (P 0x61524c4947433d34))]

theorem checkHp1_m33_65_105 : checkKAll (-33) (137) 65 105 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 105)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 105)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 105)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_105 = true := by rfl

def hp1Cert_m33_65_107 : List CertTree :=
[(B 0x655e575248474443 99 (B 0x4c4542 77 D (B 0 80 D (B 0 84 D (P 0x51)))) (P 0x605d42)),(P 0x5b57565552),(P 0x55524c464443403d),(P 0x5452),(P 0x55524c464443403d),(P 0x655e56524c4847454443)]

theorem checkHp1_m33_65_107 : checkKAll (-33) (139) 65 107 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 107)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 107)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 107)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_107 = true := by rfl

def hp1Cert_m33_65_110 : List CertTree :=
[(B 0x5946444342 92 (P 0x534f48) (B 0x6055 80 D (B 0x49 99 (P 0x45) (B 0x48 84 (P 0x674d) D)))),(P 0x6761605f5c55514d4c4643423e),(B 0x655c574f4d4948464342 87 (X 0x51 LeafCert.inExtraK0) (P 0x50)),(B 0x6356534f4d4c4342403e3d3a39 84 (P 0x38) D),(B 0x5d8e8b6647423e3a3932 92 (P 0x40) (B 0x6355 80 (P 0x4c) (P 0x5c51493d))),(P 0x625c5a4d49464443),(B 0x8b76635648474342403e2b29 92 D (P 0x645755))]

theorem checkHp1_m33_65_110 : checkKAll (-33) (142) 65 110 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 110)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 110)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 110)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_110 = true := by rfl

def hp1Cert_m33_65_119 : List CertTree :=
[(B 0x5957564f483b3938 80 (P 0x66614c) (B 0x613d 99 (B 0x6642 84 D (B 0x51 77 D (B 0 87 D (B 0 92 (P 0x50) (B 0 107 D (B 0 110 (P 0x37) (X 0 LeafCert.inExtraK0))))))) (P 0x645242))),(B 0x55524e4a443d3a35 87 (P 0x80655d533b) (B 0x493b 80 D (B 0x4f34 99 (P 0x4739) (B 0x39 84 (B 0x4838 92 (B 0 105 (P 0x33) (X 0 LeafCert.inExtraK0)) (P 0x4c)) D)))),(B 0x947c6d666159524a35 92 (B 0x5653 99 (P 0x4739) (B 0x39 84 (B 0x38 77 (P 0x40) (B 0x855f 87 D (X 0 LeafCert.inExtraK0))) D)) (P 0x6753)),(B 0x815c57524d4a4842413d 77 (P 0x44) (B 0x625f 87 D (B 0x4f3b 92 (B 0 99 (P 0x39) (X 0 LeafCert.inExtraK0)) (P 0x53)))),(B 0x605d5c5952514c4a48423d 77 (P 0x47) (P 0x47)),(B 0x7c594a443a35 87 (B 0x53523b 84 (P 0x38) (P 0x605e)) (P 0x529481625e493b)),(B 0x594a3a373530 107 D (B 0x5531 105 (P 0x33) (B 0x6260524d46 92 (B 0x534f 80 D (B 0 87 (P 0x3b) (B 0 99 (P 0x39) (B 0 84 (X 0x6538 LeafCert.inExtraK0) D)))) (P 0x646349))))]

theorem checkHp1_m33_65_119 : checkKAll (-33) (151) 65 119 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 119)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 119)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 119)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_119 = true := by rfl

def hp1Cert_m33_65_120 : List CertTree :=
[(P 0x637a594e4a4839322d),(B 0x3c3a34 99 (P 0x67625e88757466528e514b4539) (B 0x5d5139 84 (P 0x867b6562605c544d37) (B 0x63555448464337 80 (P 0x5e5b) (B 0x5e5b 92 (P 0x40) (P 0x674f))))),(B 0x7f726661514e4b49433d3c3a34 84 (P 0x37) (P 0x4c)),(B 0x8e655c56514f4e4d3d3c3a 80 (P 0x5f52) (P 0x7f615748)),(P 0x4e4c),(P 0x4645433d3c3a),(P 0x514c4b423d3c3a34),(P 0x5a57554e494847),(B 0x3c3430 107 (P 0x5a535148443d) (B 0x9744 92 (P 0x4c4b4840) (B 0x8063534b 80 D (P 0x60493d)))),(B 0x4a3b2d28 72 (P 0x4f4c4b2c2b) (B 0x352b 99 (P 0x514c4b4739) (B 0x39 110 (B 0x5d513c3a302e 80 D (P 0x5a528e866634)) (P 0x5c513a2e))))]

theorem checkHp1_m33_65_120 : checkKAll (-33) (152) 65 120 (Nat.land 0x1804a08109121020844900800000000 (rangeMask 65 120)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 120)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 120)) (-33))))) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) hp1Cert_m33_65_120 = true := by rfl

def hp0Cert_m33_65 : List (List CertTree) := [hp1Cert_m33_65_84,hp1Cert_m33_65_87,hp1Cert_m33_65_92,hp1Cert_m33_65_99,hp1Cert_m33_65_105,hp1Cert_m33_65_107,hp1Cert_m33_65_110,hp1Cert_m33_65_119,hp1Cert_m33_65_120]

theorem checkHp0_m33_65 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 65 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [72,77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_65 = true := by
  unfold hp0Cert_m33_65
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m33_65_120 ?_
  rfl

def hp0Cert_m33_72 : List (List CertTree) :=
[[],[],[(P 0x4b4a4541403d3c3b),(P 0x5f3e3d3b),(P 0x4b4a4541403d3c3b)],[(P 0x868475726d666559575654524f4e4c4a4845444039363534),(P 0x5f5c595756533e39363534),(P 0x3a39),(P 0x3a39),(B 0x6d6673605d5956534f4c4b4a48454039363534 84 (P 0x4642) (P 0x4d42))],[(B 0x88554e4a4644413d3732 87 (P 0x68595045) (B 0x595445 80 (P 0x6252) (B 0x816462 92 (P 0x3b) (B 0x40 99 (P 0x34) (B 0x47 84 (P 0x38) D))))),(P 0x5c595753514f4c4a),(B 0x5c59554341403d38 80 D (P 0x7366)),(P 0x595554533f3d3b),(P 0x595554533f3d3b),(P 0x645e595753514f4c4a)],[(P 0x625c5552514a),(P 0x67519a976662605c57524d4a4543),(P 0x67666057524f),(B 0x4f46a08d8a7f655a594a413e2e 84 (B 0x4d 87 D (P 0x645b50)) (P 0x645b4d))],[(P 0x5956524f4e),(B 0x615e5957564f4c4340 99 (B 0x51 84 D (B 0 107 D (P 0x41))) (P 0x5c51)),(P 0x52),(P 0x625e5953524f4c),(P 0x52504f4c),(P 0x52504f4c),(P 0x52)],[(P 0x625e5d56554f4a48424140),(P 0x5b56514f4e4a48),(P 0x53504f4e),(P 0x5a504f4e4a48),(P 0x605e5d56514f4a4842)]]

theorem checkHp0_m33_72 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 72 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [77,80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_72 = true := by rfl

def hp0Cert_m33_77 : List (List CertTree) :=
[[(P 0x5f504f4e4c4934)],[(P 0x62604342403e3c36)],[(P 0x8885817c73615f5d5c565453524f4e4b48403d3b3432),(P 0x57),(P 0x59554b49464544403d)],[(B 0x6261605d5c575452514f4e48453d393634 84 (P 0x42413e) (P 0x43)),(B 0x646260575655544e3e3d39 87 D (P 0x514f)),(B 0x74685957555351443d3c 84 D (P 0x5e5b54)),(P 0x534e3f3d39)],[(B 0x5a52514e4b33 99 (P 0x8d8565625c5756544f45423a3736) (B 0x4334 84 (P 0x887a766765624d4c4846413e) D)),(P 0x5352504e4d4b4645413e),(P 0x5f5a57555451)],[(B 0x625655524e4746413c3734 84 (B 0x666035 87 (P 0x38) (P 0x53504945)) (P 0x67635e578864504c35)),(B 0x568a897a746662605c55504e463c37 87 (P 0x38) (P 0x5349)),(P 0x4a43)],[(P 0x5b544e),(B 0x4e4a433c3a 105 (P 0x3f) (B 0x5246 107 (P 0x605550443d) (B 0x5049443d 92 (P 0x40) (P 0x5453)))),(P 0x807d7674625e53524a4644433c),(P 0x4746),(P 0x4f4e4a464443)],[(B 0x605d54524b484543423f3d3c 99 (P 0x4f4c) (P 0x5f4c)),(B 0x64625d554f4d484342413e3c3a 99 (P 0x4b45) (P 0x605b5445)),(P 0x565352514b4948),(P 0x71665e5d5c5b5251504f4d48),(P 0x565352514b4948),(P 0x5a5655544f),(B 0x4a3c3b35 80 D (B 0x5d48423a33 99 (P 0x4745) (P 0x5c5145)))]]

theorem checkHp0_m33_77 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 77 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [80,84,87,92,99,105,107,110,119,120] hp0Cert_m33_77 = true := by rfl

def hp0Cert_m33_80 : List (List CertTree) :=
[[],[(P 0x5f4d43)],[],[(B 0x7a6664605f5d55525150 87 D (P 0x5b)),(P 0x6054525150413f3d3b),(P 0x60545251504644423f3d3b)],[(P 0x65615a57555251504d4b4842413e3c),(P 0x615b5a)],[(B 0x6661605655524d473f3e3a 99 (P 0x39) (B 0x5b57504c48 92 (P 0x3d) (B 0x5f40 87 (P 0x38) (P 0x4f)))),(P 0x6462615756524e4c4847),(P 0x5c575652),(P 0x4a4743423c34)],[(B 0x4d 105 (P 0x42) (B 0x62525146 99 (B 0x60575655504c48 87 D (B 0 92 D (X 0 LeafCert.inExtraK0))) (P 0x5c574c48))),(P 0x607c75625953524d4c46),(P 0x5c504c),(P 0x625c5552)],[(B 0x594a433f3a 87 D (B 0x5e3b 99 (P 0x47) (B 0x7a6581666048 92 (P 0x635549) (P 0x5349)))),(B 0x685e534c4a433f 92 (P 0x7b67645f5554) (P 0x5d898254)),(P 0x7670665352514c4a4644433f)],[(B 0x433e3c3a 107 (P 0x504e4d40) (B 0x4e 92 (P 0x4f4b3f) (B 0x4d4b493f 99 (B 0x895f5d50 105 (B 0x575642 110 (X 0 LeafCert.inExtraK0) (P 0x3d)) (P 0x4642)) (P 0x5f5048)))),(B 0x544b 107 D (P 0x827a67646356554e4340)),(P 0x7a66616053514e4c4b43),(B 0x53433e 99 (P 0x5b46) (B 0x5c5b48 92 (P 0x54) (B 0 105 (B 0 107 (P 0x55) (X 0 LeafCert.inExtraK0)) (P 0x57)))),(B 0x4a3c3b3a35 92 (B 0x5e54534b3f 99 (P 0x47) (P 0x7563604948)) (P 0x605e5a534b49433f))]]

theorem checkHp0_m33_80 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 80 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [84,87,92,99,105,107,110,119,120] hp0Cert_m33_80 = true := by rfl

def hp0Cert_m33_84 : List (List CertTree) :=
[[],[(X 0x6867513c3b LeafCert.inExtraK0)],[],[(P 0x444241)],[(P 0x3b3a),(P 0x53504f4d4c474443403e),(P 0x454443403e),(P 0x4a423e3c)],[(B 0x685b56534e4d4443413d 99 D (B 0x5e 92 D (B 0x55 105 D (X 0 LeafCert.inExtraK0)))),(P 0x625d5b56),(P 0x76666461605c575552504d),(P 0x57564b),(B 0x5e5b5653403d 105 (P 0x5752) (P 0x646252))],[(P 0x5f535250),(P 0x575553),(P 0x756f645e5a5553504a49),(B 0x5d5955534a4943 99 (P 0x47) (P 0x5c5b4c))],[(P 0x5f5b56514e4c),(P 0x5a5651),(B 0x5d57514d4b49484342 99 (P 0x50) (P 0x605c5b)),(B 0x4a4843423e3c3a 107 (B 0x5e504e44 110 D (P 0x51)) (P 0x5a4e4b44))]]

theorem checkHp0_m33_84 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 84 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [87,92,99,105,107,110,119,120] hp0Cert_m33_84 = true := by rfl

def hp0Cert_m33_87 : List (List CertTree) :=
[[],[(P 0x5f5e5b59564b47),(P 0x4d)],[(B 0x5e5c5b5953525150 92 D (K 0x55)),(P 0x403e)],[(P 0x68615f54534f4c4a),(P 0x56534d4c),(B 0x68534c4a46 99 (P 0x665c5b5250) D)]]

theorem checkHp0_m33_87 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 87 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [92,99,105,107,110,119,120] hp0Cert_m33_87 = true := by rfl

def hp0Cert_m33_92 : List (List CertTree) :=
[[],[],[(P 0x4845),(P 0x4a47424140)],[(P 0x605e5d48),(P 0x615f5e5b5655545352504c4b41)],[],[(P 0x63605754),(P 0x5d57)]]

theorem checkHp0_m33_92 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 92 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [99,105,107,110,119,120] hp0Cert_m33_92 = true := by rfl

def hp0Cert_m33_99 : List (List CertTree) :=
[[],[(P 0x4b4a4947)],[(P 0x6462),(B 0x5755534f4e 105 (P 0x656261) (P 0x646261))],[(P 0x5d5c)],[(P 0x5f5d)]]

theorem checkHp0_m33_99 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 99 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [105,107,110,119,120] hp0Cert_m33_99 = true := by rfl

def hp0Cert_m33_105 : List (List CertTree) :=
[[]]

theorem checkHp0_m33_105 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 105 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [107,110,119,120] hp0Cert_m33_105 = true := by rfl

def hp0Cert_m33_107 : List (List CertTree) :=
[[(P 0x5c5a5553)]]

theorem checkHp0_m33_107 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 107 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [110,119,120] hp0Cert_m33_107 = true := by rfl

def hp0Cert_m33_110 : List (List CertTree) :=
[[(P 0x5a53)]]

theorem checkHp0_m33_110 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 110 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [119,120] hp0Cert_m33_110 = true := by rfl

def hp0Cert_m33_119 : List (List CertTree) :=
[[]]

theorem checkHp0_m33_119 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 119 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [120] hp0Cert_m33_119 = true := by rfl

def hp0Cert_m33_120 : List (List CertTree) :=
[]

theorem checkHp0_m33_120 : checkHp0Cert (-33) 0x1804a08109121020844900800000000 120 (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) [] hp0Cert_m33_120 = true := by rfl

def treeCert_m33 : List (List (List CertTree)) := [hp0Cert_m33_35,hp0Cert_m33_44,hp0Cert_m33_47,hp0Cert_m33_50,hp0Cert_m33_54,hp0Cert_m33_59,hp0Cert_m33_65,hp0Cert_m33_72,hp0Cert_m33_77,hp0Cert_m33_80,hp0Cert_m33_84,hp0Cert_m33_87,hp0Cert_m33_92,hp0Cert_m33_99,hp0Cert_m33_105,hp0Cert_m33_107,hp0Cert_m33_110,hp0Cert_m33_119,hp0Cert_m33_120]

theorem checkTree_m33 : checkForSCert (-33) (inExtraK0 (-33)) (inExtra (-33)) (inLoss (-33)) treeCert_m33 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-33 : Int))) = 0x1804a08109121020844900800000000 := by rfl
  have hA : (Nat.land 0x1804a08109121020844900800000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1804a08109121020844900800000000 = [35,44,47,50,54,59,65,72,77,80,84,87,92,99,105,107,110,119,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m33
  refine checkForSCertLoop_cons checkHp0_m33_35 ?_
  refine checkForSCertLoop_cons checkHp0_m33_44 ?_
  refine checkForSCertLoop_cons checkHp0_m33_47 ?_
  refine checkForSCertLoop_cons checkHp0_m33_50 ?_
  refine checkForSCertLoop_cons checkHp0_m33_54 ?_
  refine checkForSCertLoop_cons checkHp0_m33_59 ?_
  refine checkForSCertLoop_cons checkHp0_m33_65 ?_
  refine checkForSCertLoop_cons checkHp0_m33_72 ?_
  refine checkForSCertLoop_cons checkHp0_m33_77 ?_
  refine checkForSCertLoop_cons checkHp0_m33_80 ?_
  refine checkForSCertLoop_cons checkHp0_m33_84 ?_
  refine checkForSCertLoop_cons checkHp0_m33_87 ?_
  refine checkForSCertLoop_cons checkHp0_m33_92 ?_
  refine checkForSCertLoop_cons checkHp0_m33_99 ?_
  refine checkForSCertLoop_cons checkHp0_m33_105 ?_
  refine checkForSCertLoop_cons checkHp0_m33_107 ?_
  refine checkForSCertLoop_cons checkHp0_m33_110 ?_
  refine checkForSCertLoop_cons checkHp0_m33_119 ?_
  refine checkForSCertLoop_cons checkHp0_m33_120 ?_
  rfl

end Gk04
