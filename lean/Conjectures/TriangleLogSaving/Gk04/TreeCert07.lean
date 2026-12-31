import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m42_44_99 : List CertTree :=
[(B 0x945d3c3731302a 59 (P 0x4239) (B 0x5733 71 (P 0x777660595543) (B 0x43 72 (P 0x3f) (B 0 74 (P 0x42) (B 0x7061 77 D (B 0x625f5e4c453a 81 (B 0x48 92 (P 0x2b) (X 0 LeafCert.inExtraK0)) (P 0x36))))))),(B 0x5d5c43302b 74 (P 0x5251444239) (B 0x42 71 (P 0x7f75705945) (B 0 72 (P 0x4946453f) (B 0x756354 47 (P 0x8f615b58573d3c) (B 0x6a615839 81 (B 0x48 77 (X 0x453a LeafCert.inExtraK0) (X 0x453a LeafCert.inExtraK0)) (P 0x36)))))),(P 0x37),(P 0x37),(P 0x585752514d494544423d3a),(B 0x837f625f5d534a413a33 47 D (P 0x4c483c)),(B 0x7859 47 (P 0x8f433c) (B 0x805a574b39 74 (P 0x51) (B 0x5e58 71 (P 0x52) (B 0x63 72 (P 0x3f) (B 0 77 (X 0x3a LeafCert.inExtraK0) (X 0x3a LeafCert.inExtraK0)))))),(B 0x5d443b3230 47 (P 0x433d34312e) (B 0x5339312e 74 (P 0x51504c403d) (P 0x5e887862513d))),(B 0x3c373431302a 59 (P 0x5f574b48454240393633) (B 0x33 71 (P 0x5f8e80777459524b4543) (B 0 81 (P 0x61534b45403936) (B 0x3936 74 (P 0x58848072615751) (B 0x57 77 (P 0x6e615e534b4541) (B 0x614b4845 92 (P 0x3a32) (B 0x5f543d2e2b 72 D (K 0))))))))]

theorem checkHp1_m42_44_99 : checkKAll (-42) (101) 44 99 (Nat.land 0x900809104225800800900000000000 (rangeMask 44 99)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (-42))))) (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) hp1Cert_m42_44_99 = true := by rfl

def hp1Cert_m42_44_107 : List CertTree :=
[(B 0x4435342d2c28252322 99 (B 0x97725d24 81 (B 0x5341 77 (P 0x33) (B 0x925a45 71 (P 0x37) (B 0x43 96 (P 0x27) (B 0x39 74 D (B 0x62 59 D (B 0 72 (P 0x38) (B 0 92 (P 0x2b) (X 0 LeafCert.inExtraK0)))))))) (P 0x36958580785341)) D),(B 0x3534312c2825 71 (P 0x4c4944413d37) (B 0 72 (P 0x4d4944413d38) (B 0x7260 92 (P 0x5444402e2a) (B 0 59 (B 0x9d634440332e2a 96 (P 0x27) (B 0x39 81 (B 0x5741 74 D (B 0 77 D (X 0 LeafCert.inExtraK0))) (P 0x36))) (B 0x332e2b 74 (P 0x42) (B 0x6351 77 D (B 0x403d 96 (B 0x5b4c2a27 81 D (K 0)) (B 0x44392a27 81 (X 0x41 LeafCert.inExtraK0) (P 0x36)))))))))]

theorem checkHp1_m42_44_107 : checkKAll (-42) (109) 44 107 (Nat.land 0x900809104225800800900000000000 (rangeMask 44 107)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 107)) (-42))))) (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) hp1Cert_m42_44_107 = true := by rfl

def hp1Cert_m42_44_116 : List CertTree :=
[(B 0x4d3e2a2523221b1a16 99 (P 0x36302c2421) D),(B 0x944d433e382e2a252322 99 (P 0x363021) D),(B 0x473e3b383733312c2b2a 71 (P 0x40) (P 0x5249))]

theorem checkHp1_m42_44_116 : checkKAll (-42) (118) 44 116 (Nat.land 0x900809104225800800900000000000 (rangeMask 44 116)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (-42))))) (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) hp1Cert_m42_44_116 = true := by rfl

def hp1Cert_m42_44_119 : List CertTree :=
[(B 0x2d2522201b171312 99 (P 0x726259574b4a3c3431a05d30292421) D),(B 0x312a20 99 (B 0x5d30292421 47 (P 0x4c4b43423c3837342e28) (P 0x6f5c3938342522)) D),(B 0xa38f5d3e3331302a292421201c 74 (P 0x524c433d3835342e) (B 0x855251 47 (B 0x834d473834 72 (P 0x2c) (B 0 71 (P 0x3f) (B 0 81 (P 0x35) (B 0 92 (P 0x2b) (B 0 96 (K 0) (P 0x27)))))) (P 0x5e5c49473834))),(B 0x352924201c1917 99 (P 0x7877625d393833271b) D),(B 0x4d3e2a22201b17161312 99 (P 0x3330292421) D)]

theorem checkHp1_m42_44_119 : checkKAll (-42) (121) 44 119 (Nat.land 0x900809104225800800900000000000 (rangeMask 44 119)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (-42))))) (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) hp1Cert_m42_44_119 = true := by rfl

def hp0Cert_m42_44 : List (List CertTree) := [hp1Cert_m42_44_99,hp1Cert_m42_44_107,hp1Cert_m42_44_116,hp1Cert_m42_44_119]

theorem checkHp0_m42_44 : checkHp0Cert (-42) 0x900809104225800800900000000000 44 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [47,59,71,72,74,77,81,86,92,96,99,107,116,119] hp0Cert_m42_44 = true := by
  unfold hp0Cert_m42_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m42_44_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m42_44_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m42_44_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m42_44_119 ?_
  rfl

def hp0Cert_m42_47 : List (List CertTree) :=
[[(B 0x4b49 71 (P 0x4e) (P 0x52)),(P 0x45),(B 0x805a5749463c 71 (P 0x4e3f) (B 0x5e43 72 (P 0x5d54) (B 0x54 74 (P 0x40) (B 0 77 D (X 0 LeafCert.inExtraK0))))),(P 0x605d59574b4a46413c3736),(B 0x6053443c3b37363130 74 (B 0x625251 59 D (B 0x5733 72 (P 0x4740) (B 0x40 71 (P 0x3f) (B 0 77 D (B 0 81 (B 0 86 D (X 0 LeafCert.inExtraK0)) (P 0x39)))))) (P 0x577862)),(B 0x60453c39 92 (P 0x4440) (B 0x49403d 77 D (B 0x4c 59 (P 0x42) (P 0x61))))],[(B 0x443531302d2c28 81 (B 0x60595341 96 (P 0x392a) (B 0x775a483c36 59 D (B 0x2b 71 (P 0x37) (B 0 72 (P 0x38) (B 0 77 D (B 0 86 (P 0x34) (B 0 74 (B 0x623a 92 (X 0 LeafCert.inExtraK0) (P 0x2e)) (B 0x623a 92 (P 0x2e) (X 0 LeafCert.inExtraK0))))))))) (P 0x565341))],[(B 0x4d3e2d2823221e1c1a15 99 (P 0x4233312418) D),(B 0x4d3e2d2c23221e1a191615 99 (P 0x483938373018) D)],[(B 0x3c352d2522201f1e 99 (P 0x4a42403837363424) D),(B 0x4a3c2d2928 59 D (P 0x5952514b483d38373633)),(B 0x573c35342d2522201f1e 99 (P 0x4a424038373624) D),(B 0x4d3e2d25201e171615 99 (P 0x36353329282724) D)]]

theorem checkHp0_m42_47 : checkHp0Cert (-42) 0x900809104225800800900000000000 47 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [59,71,72,74,77,81,86,92,96,99,107,116,119] hp0Cert_m42_47 = true := by rfl

def hp0Cert_m42_59 : List (List CertTree) :=
[[(B 0x504e4542 74 (B 0x4c 77 D (P 0x60716d62)) (P 0x61594c48)),(P 0x4d4a4846433b39383634),(B 0x8e514d44433934 72 (P 0x54524c494740) (B 0x5e8066636156523d 77 (P 0x4c46) (B 0x83584c 81 (P 0x3733) (K 0x33)))),(P 0x7f7e5b5a5754534c48454342373634),(B 0x7e5f5b5a54534c48454342373634 72 (P 0x52) (X 0 LeafCert.inExtraK0)),(P 0x4e4a4846433c39383634),(B 0x5344433d3b 74 (B 0x86625148 81 (B 0 71 D (B 0 72 (P 0x47) (B 0 86 D (B 0 77 (K 0x4945) (X 0x4945 LeafCert.inExtraK0))))) (P 0x50)) (P 0x71625a4842)),(B 0x8f3c3634333027 74 (P 0x7263625f5a5780514d4b454342) (B 0x6242 71 (P 0x5f5a5957544e4b453a37) (B 0x37 86 (P 0x534a8e83807d5d43) (B 0x43 72 (P 0x4638) (B 0x88726160 81 D (B 0x57 92 (P 0x5e50483a) (B 0x3a 77 (P 0x49) (K 0x584c4b45))))))))],[(B 0x3534 71 (P 0x4c4644) (B 0 72 (P 0x4d38) (B 0 86 (P 0x504643) (B 0x726043 96 (B 0x3936 81 D (B 0x625041 74 D (B 0x42 92 D (B 0x3a 77 D (K 0x403d))))) (B 0x634844403936 81 (B 0x5741 77 D (B 0 74 (B 0x6242 92 (X 0 LeafCert.inExtraK0) (P 0x3a)) (B 0x6242 92 (P 0x3a) (X 0 LeafCert.inExtraK0)))) (P 0x5341))))))],[(B 0x4d3e2a282321 99 (P 0x302e24) D),(B 0x5d5c565243413e3b3938342e 92 (P 0x37) (P 0x4b4837)),(B 0x4d3e2c2a232221 99 (P 0x454324) D)],[(B 0x544e494640 99 (P 0x48) D),(B 0x81514d3b393834312e2c2a 99 (P 0x30) D),(B 0x6152513b39383431 99 (P 0x47433d3330) D),(P 0x7e5c5748474342393834),(P 0x525185807e4c40),(B 0x4d3e2a25222120 99 (P 0xa09f81625d5c423330) D)]]

theorem checkHp0_m42_59 : checkHp0Cert (-42) 0x900809104225800800900000000000 59 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [71,72,74,77,81,86,92,96,99,107,116,119] hp0Cert_m42_59 = true := by rfl

def hp0Cert_m42_71 : List (List CertTree) :=
[[(P 0x473823),(B 0x76716f6261605c514e4d4847433f2d 86 (P 0x977f7558565554453830) (B 0x84565554534946454230 77 (P 0x27) (P 0x3a2e))),(B 0x605c514e473f3c312d 86 (B 0x73577659544a45433430 81 D (P 0x5b48)) (P 0x4342373430)),(P 0x4a4742403f373635342d),(B 0x605c514e473f342d 74 (P 0x36) (P 0x524c9288837f787362615a4b4439)),(B 0x836261605c59514e48473f3c39342d2a 86 (P 0x7c756357565554523830) (B 0x8455545350494630 77 (P 0x5b3731) (P 0x4b27)))],[(B 0x5d4d474544 99 (P 0x48) D),(B 0x604e4d47433f36352d2b23 99 (P 0x424127) D),(B 0x4e473f3c3a35 99 (P 0x48424130) D)],[(B 0x5247453f3e3b3a 99 (P 0x5448) D),(B 0x604d473f3e3c3a312d2c2b 92 (P 0x61584b4034) (P 0x615b524534)),(B 0x554d4947453f3e3b3a38 99 (P 0x4839) D),(B 0x529490604d47433f3e3a36312d2c 99 (P 0x484539) D)],[(B 0x5c4a44433f3835 99 (P 0x3e36) D),(P 0x3e38),(B 0x4a47443f3835 99 (P 0x3e36) D)]]

theorem checkHp0_m42_71 : checkHp0Cert (-42) 0x900809104225800800900000000000 71 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [72,74,77,81,86,92,96,99,107,116,119] hp0Cert_m42_71 = true := by rfl

def hp0Cert_m42_72 : List (List CertTree) :=
[[(B 0x574a 81 (P 0x5950) (P 0x6050)),(B 0x4d473529 99 (P 0x554b49302b) D),(P 0x514d33)],[(B 0x614b3e3c3b383734 96 (P 0x6b605a45) (P 0x705a45)),(B 0x4a474441 86 (P 0x45) (P 0x765a46)),(B 0x63544e4a47 99 (P 0x5649) D),(P 0x5651),(B 0x4a474441 99 (P 0x514948) D)],[(B 0x5746434140 81 (P 0x44) (P 0x6050)),(P 0x50848161594c4a4341403d3b38),(P 0x5c544d494745433b38),(B 0x524c494746454341 92 (P 0x5444) D),(P 0x514d4c494746444342),(B 0x4d473b38353431 99 (B 0x615c5251 92 (P 0x5855544944423d) (P 0x4c493d3a36)) D),(B 0x8d433e34312e28 99 (B 0x5c776261605d 92 (P 0x6d5f5a4b38) (P 0x4c47403d)) D)]]

theorem checkHp0_m42_72 : checkHp0Cert (-42) 0x900809104225800800900000000000 72 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [74,77,81,86,92,96,99,107,116,119] hp0Cert_m42_72 = true := by rfl

def hp0Cert_m42_74 : List (List CertTree) :=
[[(B 0x6b61514d48474333 86 (P 0x553c3931) (B 0x8683757066635a564b46403c30 81 (B 0x5f 92 (X 0 LeafCert.inExtraK0) (P 0x49)) (B 0x5f5741 92 D (K 0x2b)))),(B 0x5144433937353432 77 (P 0x4c2e) (P 0x545352504c3633)),(P 0x4a4631),(B 0x8457514743393432 77 (P 0x4c2e) (P 0x545352504c3633)),(B 0x806160514b4745434239363433302a 81 (P 0x53) (B 0x57 92 (B 0x625b5a50 86 D (X 0 LeafCert.inExtraK0)) (P 0x705f5a4c49)))],[(B 0x474340 99 (B 0x5142 81 (P 0x8372625a574441) (P 0x756d696257564441)) D),(B 0x57474443 99 (B 0x5142 96 (P 0x45) (B 0x62535245 86 D (B 0x56 92 (X 0 LeafCert.inExtraK0) (P 0x49)))) D),(B 0x5756514443 92 (P 0x53524c4948) (P 0x5b4c))],[(B 0x524a433d3b3938 99 (P 0x5c514742) D),(P 0x524a464443423d3a383534),(P 0x47433e3d),(P 0x524a464443423a383534)]]

theorem checkHp0_m42_74 : checkHp0Cert (-42) 0x900809104225800800900000000000 74 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [77,81,86,92,96,99,107,116,119] hp0Cert_m42_74 = true := by rfl

def hp0Cert_m42_77 : List (List CertTree) :=
[[(B 0x62605d5a585751393331 92 (P 0x4c) (B 0x50 86 (P 0x4e) (X 0 LeafCert.inExtraK0))),(P 0x5f5b5958575554514e4c4b4a49484641403c36343331),(B 0x756d6b6362605c585754514b494544423c3b3a363331 86 (P 0x3430) (K 0x30)),(B 0x626053514b48454239 81 D (B 0x585749 86 (P 0x4e) (P 0x5b52)))],[(B 0x574a47443a322e 99 (P 0x484530) D),(B 0x625c5651 92 (P 0x534b) (P 0x75745f5a))],[(P 0x5543403e3c373331),(B 0x8174614d4b403e3c 99 (P 0x36) D),(P 0x43403e3c373331)]]

theorem checkHp0_m42_77 : checkHp0Cert (-42) 0x900809104225800800900000000000 77 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [81,86,92,96,99,107,116,119] hp0Cert_m42_77 = true := by rfl

def hp0Cert_m42_81 : List (List CertTree) :=
[[(P 0x38353433),(P 0x54535144424140393736353433)],[(B 0x507d735a594e4745443d32 99 (P 0x4c) D),(B 0x726055514a 92 (P 0x5453) (B 0x63 96 (P 0x4c) (X 0x58504c LeafCert.inExtraK0)))],[(P 0x4b4a47),(P 0x635c5a53504d4c4a474441)],[(P 0x59524e4c4a),(P 0x4b4a43),(P 0x5653504c4a),(P 0x52),(P 0x3e3d3b)]]

theorem checkHp0_m42_81 : checkHp0Cert (-42) 0x900809104225800800900000000000 81 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [86,92,96,99,107,116,119] hp0Cert_m42_81 = true := by rfl

def hp0Cert_m42_86 : List (List CertTree) :=
[[(P 0x433d3c3a3937),(P 0x8862605d5b58575554514e4c4a494847464543413c3934)],[(P 0x403d)],[(B 0x54524e4d 99 (P 0x53) D),(P 0x55524e4d4c49474645)],[(B 0x5f5e76615a564e4b4a433c3a38 99 (P 0x3e) D),(P 0x544844433c),(P 0x5b5a55544e4c4a4644)]]

theorem checkHp0_m42_86 : checkHp0Cert (-42) 0x900809104225800800900000000000 86 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [92,96,99,107,116,119] hp0Cert_m42_86 = true := by rfl

def hp0Cert_m42_92 : List (List CertTree) :=
[[(P 0x46413a38)],[(P 0x484742),(P 0x45)],[(P 0x484642403e),(P 0x514d4c4b454240)],[(P 0x5a5554514b4a),(B 0x615f56524b4a4342 99 (P 0x47) D)]]

theorem checkHp0_m42_92 : checkHp0Cert (-42) 0x900809104225800800900000000000 92 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [96,99,107,116,119] hp0Cert_m42_92 = true := by rfl

def hp0Cert_m42_96 : List (List CertTree) :=
[[],[(K 0x6261605e5b595655424140)],[],[(P 0x5e47)]]

theorem checkHp0_m42_96 : checkHp0Cert (-42) 0x900809104225800800900000000000 96 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [99,107,116,119] hp0Cert_m42_96 = true := by rfl

def hp0Cert_m42_99 : List (List CertTree) :=
[[],[],[(P 0x50),(P 0x615c59585653524a49)]]

theorem checkHp0_m42_99 : checkHp0Cert (-42) 0x900809104225800800900000000000 99 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [107,116,119] hp0Cert_m42_99 = true := by rfl

def hp0Cert_m42_107 : List (List CertTree) :=
[]

theorem checkHp0_m42_107 : checkHp0Cert (-42) 0x900809104225800800900000000000 107 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [116,119] hp0Cert_m42_107 = true := by rfl

def hp0Cert_m42_116 : List (List CertTree) :=
[]

theorem checkHp0_m42_116 : checkHp0Cert (-42) 0x900809104225800800900000000000 116 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [119] hp0Cert_m42_116 = true := by rfl

def hp0Cert_m42_119 : List (List CertTree) :=
[]

theorem checkHp0_m42_119 : checkHp0Cert (-42) 0x900809104225800800900000000000 119 (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) [] hp0Cert_m42_119 = true := by rfl

def treeCert_m42 : List (List (List CertTree)) := [hp0Cert_m42_44,hp0Cert_m42_47,hp0Cert_m42_59,hp0Cert_m42_71,hp0Cert_m42_72,hp0Cert_m42_74,hp0Cert_m42_77,hp0Cert_m42_81,hp0Cert_m42_86,hp0Cert_m42_92,hp0Cert_m42_96,hp0Cert_m42_99,hp0Cert_m42_107,hp0Cert_m42_116,hp0Cert_m42_119]

theorem checkTree_m42 : checkForSCert (-42) (inExtraK0 (-42)) (inExtra (-42)) (inLoss (-42)) treeCert_m42 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-42 : Int))) = 0x900809104225800800900000000000 := by rfl
  have hA : (Nat.land 0x900809104225800800900000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x900809104225800800900000000000 = [44,47,59,71,72,74,77,81,86,92,96,99,107,116,119] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m42
  refine checkForSCertLoop_cons checkHp0_m42_44 ?_
  refine checkForSCertLoop_cons checkHp0_m42_47 ?_
  refine checkForSCertLoop_cons checkHp0_m42_59 ?_
  refine checkForSCertLoop_cons checkHp0_m42_71 ?_
  refine checkForSCertLoop_cons checkHp0_m42_72 ?_
  refine checkForSCertLoop_cons checkHp0_m42_74 ?_
  refine checkForSCertLoop_cons checkHp0_m42_77 ?_
  refine checkForSCertLoop_cons checkHp0_m42_81 ?_
  refine checkForSCertLoop_cons checkHp0_m42_86 ?_
  refine checkForSCertLoop_cons checkHp0_m42_92 ?_
  refine checkForSCertLoop_cons checkHp0_m42_96 ?_
  refine checkForSCertLoop_cons checkHp0_m42_99 ?_
  refine checkForSCertLoop_cons checkHp0_m42_107 ?_
  refine checkForSCertLoop_cons checkHp0_m42_116 ?_
  refine checkForSCertLoop_cons checkHp0_m42_119 ?_
  rfl

def hp1Cert_m40_42_51 : List CertTree :=
[]

theorem checkHp1_m40_42_51 : checkKAll (-40) (53) 42 51 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 51)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_51 = true := by rfl

def hp1Cert_m40_42_54 : List CertTree :=
[(P 0x61605e5d)]

theorem checkHp1_m40_42_54 : checkKAll (-40) (56) 42 54 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 54)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_54 = true := by rfl

def hp1Cert_m40_42_57 : List CertTree :=
[]

theorem checkHp1_m40_42_57 : checkKAll (-40) (59) 42 57 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_57 = true := by rfl

def hp1Cert_m40_42_66 : List CertTree :=
[(P 0x5b5a57),(P 0x5b5a57)]

theorem checkHp1_m40_42_66 : checkKAll (-40) (68) 42 66 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_66 = true := by rfl

def hp1Cert_m40_42_72 : List CertTree :=
[(P 0x574f4c),(P 0x5e5b584f),(B 0x5e5a58554f4c49 54 (P 0x54) (P 0x4e))]

theorem checkHp1_m40_42_72 : checkKAll (-40) (74) 42 72 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_72 = true := by rfl

def hp1Cert_m40_42_84 : List CertTree :=
[(B 0x43403a34 72 (P 0x7e615b585755524f4b3f) (B 0 54 (P 0x615e5b58554e4c49463f36) (B 0x3f36 66 (P 0x5d7e766f6c646157524b483c) (B 0x6458524c4b3c 57 (P 0x4945) (P 0x544e454239))))),(B 0x4e4c494643403f3a 66 (P 0x3c) (B 0x72645442 57 D (K 0x4539))),(B 0x4943403a 54 (P 0x827672645b4e3f) (P 0x827e58554e3f)),(P 0x524b4948),(B 0x4e4c494643403f3a 66 (P 0x3c) (P 0x5e42))]

theorem checkHp1_m40_42_84 : checkKAll (-40) (86) 42 84 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 84)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_84 = true := by rfl

def hp1Cert_m40_42_87 : List CertTree :=
[(B 0x81524540 66 (P 0x58554e4b) (B 0x4e7f57 54 (P 0x4c) (P 0x6461))),(B 0x5b554f4c494540 66 (P 0x4b48) (P 0x5448)),(P 0x4b49),(P 0x58554c4948)]

theorem checkHp1_m40_42_87 : checkKAll (-40) (89) 42 87 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_87 = true := by rfl

def hp1Cert_m40_42_99 : List CertTree :=
[(B 0x3d312e2d2b25 54 (B 0x884b3c3936 87 (P 0x5d4e4940) (P 0x4c49454037)) (B 0 87 (P 0x72615b4c96644f49403a373027) (B 0x3027 72 (P 0x524f4e4b4946453936) (B 0x4f36 66 (B 0x64615a524b3c 57 (B 0x634e39 84 (K 0x4c4533) (P 0x3a2a)) (B 0x96635b4e 84 (P 0x43332a) (X 0x452a LeafCert.inExtraK0))) (B 0x9672646157524b3c 57 (P 0x43) (P 0x544e4539)))))),(B 0x645b58554f4c49403f3d3a373431302e2b 66 (P 0x3c33) (P 0x604e33)),(B 0x3d3a34312e2b 66 (B 0x5a4b433c 72 (P 0x5e5d5b4f4e4942) (P 0x4948454239)) (B 0x7c5e5d5b5a4f4c43 54 (B 0 72 (P 0x5554494539) (P 0x494636)) (P 0x63585545))),(B 0x5a4b3d3c34 57 (P 0x5e5d5b5749433a) (P 0x5e5749433a)),(B 0x3d3a34312e2b 66 (B 0x5e975d5a4c4b433c 54 D (P 0x4e45)) (B 0x7c6d615e5b4f4c43 54 (B 0 72 (X 0 (LeafCert.neither [51,66] [(50,[(-52,-1),(-37,1)]),(35,[(-52,1),(-48,-1),(-34,-1)]),(5,[(-52,-1)]),(21,[(-48,-1)])] [51,66] [[(5,1),(35,1),(50,1),(51,1),(81,1),(96,1)],[(5,-1),(21,1),(50,-1),(65,1),(66,1),(80,1),(81,-1),(96,-1)]] 0x100020000000c000800000020 1 [(-64,-2),(-49,-2),(-48,-1),(-34,2)])) (P 0x494636)) (B 0x815545 72 D (P 0x36)))),(P 0x605e5b58554f4e4c49403f3d3a373431302e2b)]

theorem checkHp1_m40_42_99 : checkKAll (-40) (101) 42 99 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 99)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_99 = true := by rfl

def hp1Cert_m40_42_105 : List CertTree :=
[(B 0x30 54 (B 0x973f3c393631 84 (P 0x5a5857544e4b42) (B 0x573a 87 (P 0x524e4b4237) (B 0x61524e37 57 (P 0x34) (P 0x5b40)))) (B 0x31 84 (P 0x4c4396934e3f3a) (B 0x3f 66 (P 0x7c6d5e4f8a64615a573c33) (B 0 57 (P 0x615a553d3934) (B 0x5d978a7c7b6461423934 72 (P 0x43) (P 0x58544b)))))),(B 0x4e3f3c393633 66 (B 0x5a4b 57 (P 0x403d34) (P 0x8a614234)) (P 0x7e5a4b)),(B 0x34312e2b 84 (P 0x935d5b524c4643403d3a30) (B 0x30 87 (P 0x4842918e755b4e4945403f372d) (P 0x706355918e615e584945403f372d))),(P 0x584f4b49464543403f3d3734),(P 0x4f4c4846454342403f3c),(B 0x5d855e5b524943403f3a373431 72 (P 0x4b48) (P 0x4c48)),(B 0x52403734312e 66 (P 0x615a554645423f) (B 0x8481645533 72 (P 0x4b4839) (P 0x5e5b544e4b3c))),(B 0x2b25 54 (B 0x31 51 (B 0x302d 66 (P 0x5a575448423f3c3933) (B 0 57 (B 0x5a 87 (P 0x918e886461604e403d37) (P 0x938d6142403c)) (P 0x5b58524f4c4993908d755a39))) (B 0x2e24 57 (B 0x33302d 87 (P 0x5a57488b88854e3c37) (B 0x403c37 66 (P 0x5448423f3d39) (B 0x615a42 84 (P 0x5b554c) (P 0x49433f3a)))) (B 0x342a 66 (B 0x4b3d 72 (P 0x737064635d4c463c39) (P 0x878163615a4e4c463c39)) (P 0x6a64635e5b5855524f4c4943905a3d)))) (B 0x973f393631302d27 66 (P 0x73605a4845423c) (B 0 72 (P 0x604f484645423c) (B 0x46 87 (P 0x60544e49484540) (B 0x7b6054 51 (P 0x4b493c37) (P 0x5d52493c))))))]

theorem checkHp1_m40_42_105 : checkKAll (-40) (107) 42 105 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 105)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_105 = true := by rfl

def hp1Cert_m40_42_117 : List CertTree :=
[(B 0x34312b25221f1c 54 (P 0x403f3c3936) (B 0x4027 105 (P 0x3736) (B 0x462d1e 99 (B 0x4f36 57 (B 0x21 72 (B 0x604b39 66 (P 0x2a) (P 0x5243)) (B 0x4e39 66 (B 0x635243 84 (P 0x4b453c) (B 0x453c 87 (P 0x30) (X 0 LeafCert.inExtraK0))) (P 0x453c3a2a))) (B 0x3a21 66 (P 0x88817f7e7c5a432a) (B 0x432a 72 (P 0x4b39) (B 0x7f6452 84 (P 0x4c453c) (B 0x3c33 87 (P 0x30) (X 0 LeafCert.inExtraK0)))))) (B 0x4f3d3624 57 (P 0x5e5b554c433a21) (B 0x4e3a21 87 (P 0x615b) (P 0x885b)))))),(B 0x46403f39373431 99 (B 0x483d36 72 D (P 0x5d)) (P 0x4f4c483d36)),(B 0x4f403934312b272522 54 (P 0x3f3a37) (B 0x4637 66 (P 0x43423c2a) (B 0 99 (P 0x4b49483d36) (B 0x5e3624 84 (P 0x55544e) (P 0x4c45))))),(P 0x5593817e5e524f4b403d3a34312b),(P 0x4f4c4948403d3a39363431),(P 0x3c3a393634),(P 0x4e4c4948403d3a39363431),(B 0x4f3d3a3934312b2725 66 (P 0x5d5b5a524b2a) (P 0x6d5e4c4b48362a)),(B 0x46403f39373431 66 (P 0x827b615a4b) (P 0x43423c))]

theorem checkHp1_m40_42_117 : checkKAll (-40) (119) 42 117 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 117)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_117 = true := by rfl

def t_m40_42_120_0 : CertTree := (B 0x3128251f1c1610 54 (P 0x5e5b5855524f4c494643403a342e2b1e) (B 0x3a12 105 (B 0x21 87 (B 0x644e402d27 84 (P 0xa0978160453f) (P 0x7661605b4945)) (B 0x40 66 (B 0x615a553c372d1e 57 (P 0x7c7b5b2e) (P 0x302e2a15)) (P 0x7f7b70646055463c1e))) (B 0x2d 57 (B 0x2e2a15 66 (P 0x5a524f4c4b463730) (B 0x8e5a5537 87 (P 0x42403933) (P 0x4f494540))) (B 0x2e21 66 (B 0x5a55371e 87 (P 0x6361605249434034) (B 0x40 84 (P 0x8e85817e73615b43) (P 0x45349a8e7f615749432a))) (B 0x55371e 87 (B 0x645b40 99 (P 0x6d61605e5852493427) (P 0x8e8b61a69752342a27)) (B 0x40 84 (B 0x528d876a646149453c332a 72 D (P 0x30)) (B 0x6448433c332a 99 (B 0xaf614f4b3027 72 (P 0x24) (P 0x3f)) (P 0x577f61a65d4f))))))))
theorem ct_m40_42_120_0 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 51 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_42_120_0 = true := by rfl
def t_m40_42_120_1 : CertTree := (B 0x46403a34312e2b28251f1c16 99 (P 0x605e5b5855524f4c4943) (B 0x491b 87 (B 0x5b5527 66 (P 0x332a24) (P 0x605e584f4c1e)) (B 0x5527 105 (P 0x5b58524f4b3f2d21) (B 0x2d 57 (P 0x3315) (B 0x3921 66 (B 0x5a4c 72 (P 0x726c645224) (B 0x524824 84 (P 0x302a) (P 0x583c2a))) (B 0x4c1e 84 (B 0x583c2a 72 (P 0x3624) (P 0x4e4836)) (P 0x5e58483c2a)))))))
theorem ct_m40_42_120_1 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 54 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_42_120_1 = true := by rfl
def t_m40_42_120_2 : CertTree := (B 0x3a312e2d 72 (P 0x8e88524f4b) (B 0x9693885243403d 84 (P 0x4e) (P 0x5857)))
theorem ct_m40_42_120_2 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 57 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_42_120_2 = true := by rfl
def t_m40_42_120_3 : CertTree := (B 0x5a3a37343128251f 87 (P 0x45403f2d27) (B 0x4c847b554b40 57 (P 0x2d21) (B 0x3321 84 (B 0 72 (P 0x8e824e4236) (P 0x48423c363024)) (B 0x5e3c2a 72 (X 0x30 LeafCert.inExtraK0) (P 0x4230)))))
theorem ct_m40_42_120_3 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 66 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_42_120_3 = true := by rfl
def t_m40_42_120_4 : CertTree := (B 0x3a3734312d2825 57 (P 0x4342403d362e) (P 0x726460524c494342403d392e))
theorem ct_m40_42_120_4 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 72 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_42_120_4 = true := by rfl
def t_m40_42_120_5 : CertTree := (P 0x4c3c3a3736343130)
theorem ct_m40_42_120_5 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 84 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_42_120_5 = true := by rfl
def t_m40_42_120_6 : CertTree := (P 0x605b55544c48403a393734)
theorem ct_m40_42_120_6 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 87 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_42_120_6 = true := by rfl
def t_m40_42_120_7 : CertTree := (B 0x3a3128251f1c 87 (B 0x5b439c9693554f4027 57 D (P 0x61605e58524921)) (B 0xa927 72 (P 0x544f4b3d36) (B 0x4f24 66 (P 0x3f96847e6055524b371e) (B 0x4c372d1e 57 (B 0x915a52332e 84 (X 0x5d49 LeafCert.inExtraK0) (P 0x43)) (B 0x61545239332e 84 (P 0x4e4943) (P 0x584943))))))
theorem ct_m40_42_120_7 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 99 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_42_120_7 = true := by rfl
def t_m40_42_120_8 : CertTree := (B 0x3a312e2d 66 (P 0x75605a4b3c3730) (B 0x8b7f5a37 87 (P 0x403933) (B 0 72 (P 0x5452433d33) (B 0x97575242 99 (P 0x483934) (P 0x635e34)))))
theorem ct_m40_42_120_8 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 105 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_42_120_8 = true := by rfl
def t_m40_42_120_9 : CertTree := (B 0x373431282522211f 66 (P 0x5a45423c) (B 0 72 (P 0x5245423c39) (B 0 51 (B 0x524f4c4943403d3a24 87 (P 0x3c) (P 0x5e5b3c)) (B 0x903d 54 (P 0x5e5855524f4c49434027) (P 0x64a68481554f4c4b4027)))))
theorem ct_m40_42_120_9 : checkOneKTree (-40) (122) 42 120 0x1200208009001040248040000000000 0x1000000000000000000040000000000 0x304a0190c225860a4c908964224820 117 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_42_120_9 = true := by rfl
def hp1Cert_m40_42_120 : List CertTree := [t_m40_42_120_0,t_m40_42_120_1,t_m40_42_120_2,t_m40_42_120_3,t_m40_42_120_4,t_m40_42_120_5,t_m40_42_120_6,t_m40_42_120_7,t_m40_42_120_8,t_m40_42_120_9]

theorem checkHp1_m40_42_120 : checkKAll (-40) (122) 42 120 (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 120)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_42_120 = true := by
  have hPc : (Nat.land 0x1200208009001040248040000000000 (rangeMask 42 120)) = 0x1200208009001040248040000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) = 0x1000000000000000000040000000000 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 120)) (-40))))) = 0x304a0190c225860a4c908964224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m40_42_120
  refine checkKAll_of_dirs (cs1 := [t_m40_42_120_5,t_m40_42_120_6,t_m40_42_120_7,t_m40_42_120_8,t_m40_42_120_9]) (aBits := [51,54,57,66,72]) (bBits := [84,87,99,105,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m40_42_120_0 ?_; refine checkKDirList_cons_tree ct_m40_42_120_1 ?_; refine checkKDirList_cons_tree ct_m40_42_120_2 ?_; refine checkKDirList_cons_tree ct_m40_42_120_3 ?_; refine checkKDirList_cons_tree ct_m40_42_120_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m40_42_120_5 ?_; refine checkKDirList_cons_tree ct_m40_42_120_6 ?_; refine checkKDirList_cons_tree ct_m40_42_120_7 ?_; refine checkKDirList_cons_tree ct_m40_42_120_8 ?_; refine checkKDirList_cons_tree ct_m40_42_120_9 ?_; rfl

def hp0Cert_m40_42 : List (List CertTree) := [hp1Cert_m40_42_51,hp1Cert_m40_42_54,hp1Cert_m40_42_57,hp1Cert_m40_42_66,hp1Cert_m40_42_72,hp1Cert_m40_42_84,hp1Cert_m40_42_87,hp1Cert_m40_42_99,hp1Cert_m40_42_105,hp1Cert_m40_42_117,hp1Cert_m40_42_120]

theorem checkHp0_m40_42 : checkHp0Cert (-40) 0x1200208009001040248040000000000 42 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [51,54,57,66,72,84,87,99,105,117,120] hp0Cert_m40_42 = true := by
  unfold hp0Cert_m40_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_42_120 ?_
  rfl

def hp1Cert_m40_51_84 : List CertTree :=
[(B 0x4b45423f 57 (B 0x605d5b48 66 (P 0x615e5749) (P 0x4687615549)) (P 0x6055524c49484640)),(B 0x5b4c49 66 (P 0x55524e) (P 0x605d5552)),(P 0x61585554524e4c4b49484543),(P 0x5e5b5755524f4e4c4b49484643)]

theorem checkHp1_m40_51_84 : checkKAll (-40) (95) 51 84 (Nat.land 0x1200208009001040248040000000000 (rangeMask 51 84)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_51_84 = true := by rfl

def hp1Cert_m40_51_87 : List CertTree :=
[(B 0 54 (P 0x617b756460494843403f) D),(P 0x57524e4b494643393734),(P 0x57524e4b494643393734),(B 0x3f3a3734302e28 57 (B 0x5b403d 66 (P 0x5e5d5a524f4e3c) (P 0x7f7b787661605d5a553c)) (P 0x5b4e4b886452484543403d3c2a))]

theorem checkHp1_m40_51_87 : checkKAll (-40) (98) 51 87 (Nat.land 0x1200208009001040248040000000000 (rangeMask 51 87)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 87)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 87)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_51_87 = true := by rfl

def hp1Cert_m40_51_99 : List CertTree :=
[(B 0x4b3c37 87 (B 0x61605d57544e45423f 57 (P 0x3a) (P 0x3d)) (B 0 57 (B 0x8d5b403a39 72 (P 0x524f494842) (P 0x6c605d5249)) (B 0x8d403a39 66 (P 0x6f64635e5246) (P 0x6f64615246)))),(B 0x3d3c3a 87 (B 0x604e48423f 66 (P 0x57) (P 0x6461)) (P 0x615e58524c49454340)),(P 0x63615e57554c4b4543423d3c3a373634),(P 0x58524e4b493f3d3a3634),(P 0x7264615b554c4b4543423d3c3a373634),(B 0x6461605e58524f4c4943403d3a37342e2b28 72 (P 0x3930) (P 0x97574e3f30))]

theorem checkHp1_m40_51_99 : checkKAll (-40) (110) 51 99 (Nat.land 0x1200208009001040248040000000000 (rangeMask 51 99)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_51_99 = true := by rfl

def hp1Cert_m40_51_105 : List CertTree :=
[(B 0x31302d2a 87 (P 0x6c61605d5b5a574e4b45423f3c3633) (B 0x3f 72 (B 0x605d5a524f4e4b45423c3633 66 (P 0x4334) (P 0x3d34)) (B 0x52 57 (B 0x4f402e 99 (P 0x635b5855433a373634332b) (B 0x973d36 66 (P 0x5b5857544b34) (P 0x64615e5a3c3734))) (B 0x402e 99 (P 0x856361605e5b5a4f483d3936) (P 0x6058554c493d3a373634332b))))),(B 0x3a393734 87 (P 0x84817b5a544e483c) (B 0x725e468d524943403f 66 (P 0x3c) (P 0x5d3c))),(B 0 87 (B 0x615a4e453c 84 (P 0x877e5d5b524b42) (P 0x87785b57)) (B 0x73613f37 57 (B 0x5e5a4b4643403d 72 (B 0 84 D (K 0)) (P 0x5d)) (B 0x5a4b4946433d 84 (P 0x4e) D))),(P 0x5a574e49463f3c),(P 0x5a57524e49463f3c),(B 0x8a817864615a4e4b453c 57 (P 0x3d) (B 0 84 (B 0x5b 72 (P 0x4c) (P 0x3a)) D)),(B 0x453a393734 87 (P 0x524f4e4948403c) (B 0x8d7b64 72 (B 0x48 66 (P 0x6352463c) (P 0x615d463c)) (P 0x615e58575248)))]

theorem checkHp1_m40_51_105 : checkKAll (-40) (116) 51 105 (Nat.land 0x1200208009001040248040000000000 (rangeMask 51 105)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_51_105 = true := by rfl

def hp1Cert_m40_51_117 : List CertTree :=
[(B 0x5855524c494643403d3a342e2d2b28 57 (P 0x2a) (P 0x615b)),(B 0x454236975a554e4b3f3c34302d 72 (P 0x432e) (B 0x5d2e 99 (B 0x2b 87 (B 0 84 (X 0 LeafCert.inExtraK0) (X 0 (LeafCert.neitherK0 [(21,[(-66,-1),(-48,-1)])]))) (P 0x37)) (P 0x602b))),(P 0x4543423f36343330),(P 0x4643),(B 0x875d5a4e4b3c363433302d 72 (P 0x2e) (P 0x524f46)),(B 0x3f3c302d27 72 (P 0x8757544e4b4836332e) (B 0x522e 66 (P 0x6358554c46433428) (B 0x5a343328 99 (B 0x7e554f4b362b 87 (P 0x4e) (P 0x42)) (P 0x7f4f4e4c362b))))]

theorem checkHp1_m40_51_117 : checkKAll (-40) (128) 51 117 (Nat.land 0x1200208009001040248040000000000 (rangeMask 51 117)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_51_117 = true := by rfl

def t_m40_51_120_0 : CertTree := (B 0x3127241e1b 57 (B 0x39211f 105 (B 0x5a3f33302d 99 (B 0x4845 66 (P 0x3425) (P 0x43373425)) (P 0x61524845)) (B 0x4b9a978b5a2d 87 (P 0x484542403c) (B 0x40 66 (B 0x61523c25 72 (P 0x5ea22e) (P 0x4f2e)) (P 0x55523c2825)))) (P 0x5d5b5855524c494643403d3a37362b2825211f1c))
theorem ct_m40_51_120_0 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 54 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_51_120_0 = true := by rfl
def t_m40_51_120_1 : CertTree := (B 0x37342e2d2825 54 (P 0x605e5b4f4c433d3a27) (B 0x81554f3d3a24 66 (P 0x524b4339) (B 0 105 (P 0x43423c39) (B 0x438e5a392a 84 (P 0x42) (P 0x765e)))))
theorem ct_m40_51_120_1 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 57 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_51_120_1 = true := by rfl
def t_m40_51_120_2 : CertTree := (B 0xa2935a4643342e2d251f 54 (P 0x3f3d36) (B 0x8e554b3a21 84 (B 0x42 87 (B 0x615e5b5749 72 (P 0x39) (B 0 99 (K 0) (P 0x24))) (P 0x49484530)) (B 0 87 (P 0x4948454230) (P 0x584e4945))))
theorem ct_m40_51_120_2 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 66 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_51_120_2 = true := by rfl
def t_m40_51_120_3 : CertTree := (B 0x4f43392e2d 54 (P 0x4b4948403d3a36) (B 0xa5553d3a2b28 66 (P 0x5248423f3c37) (P 0x52488b4b4237)))
theorem ct_m40_51_120_3 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 72 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_51_120_3 = true := by rfl
def t_m40_51_120_4 : CertTree := (B 0x5b43 54 (P 0x605d544540) (P 0x8b8564554e))
theorem ct_m40_51_120_4 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 84 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) false t_m40_51_120_4 = true := by rfl
def t_m40_51_120_5 : CertTree := (B 0x5b43 54 (P 0x605d544540) (P 0x4e453f))
theorem ct_m40_51_120_5 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 87 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_51_120_5 = true := by rfl
def t_m40_51_120_6 : CertTree := (B 0x4f43392e2d 54 (P 0x45403d3a36) (B 0xa5553d3a2b28 66 (P 0x5d48423f3c37) (P 0x5d488b524b4237)))
theorem ct_m40_51_120_6 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 99 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_51_120_6 = true := by rfl
def t_m40_51_120_7 : CertTree := (B 0x5a432e251f 54 (P 0x8e6361403f36302d) (B 0x2821 99 (B 0x554b3c 72 (B 0x63615d523d2d24 84 (P 0x5446) (P 0x8b42)) (P 0x63888582524f463d392b)) (B 0x55 72 (P 0x9d93725d4b463d3c3a392b) (B 0x3c9d6361523d24 84 (B 0x5e4b974e4642 87 (P 0x4937) (X 0x37 LeafCert.inExtraK0)) (B 0x584e46 87 (P 0x493a3733) (P 0x4c453a3733))))))
theorem ct_m40_51_120_7 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 105 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_51_120_7 = true := by rfl
def t_m40_51_120_8 : CertTree := (B 0xa627221e1b 57 (B 0x5e5b55524c4946433d3a372e2b28251c 72 (P 0x4e36) (P 0x636039)) (B 0x21 72 (B 0x974836302e2d 84 (P 0x43423c) (B 0 87 (P 0x43423c) (B 0x904e 99 (P 0x9360877f5b55452b) (B 0x8760452b 66 D (P 0x5d4b493d28))))) (B 0x432e 66 (B 0x4b8e8b7c5552483634302d 99 (B 0x602b 105 (P 0x5d46) (P 0x25)) (P 0x6c605d2b)) (B 0x28 105 (P 0x977f635a52483f36302d25) (B 0x55522d25 99 (B 0x4f46332b 84 (P 0x5b4e45) (P 0x615d5b45)) (B 0x4b825d4e4c494633302b 87 (B 0x3d 84 (P 0x37) (X 0 LeafCert.inExtraK0)) (P 0x583d)))))))
theorem ct_m40_51_120_8 : checkOneKTree (-40) (131) 51 120 0x1200208009001040248000000000000 0x1000000000000000008000000000000 0x304a0190c225860a44908964224000 117 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) true t_m40_51_120_8 = true := by rfl
def hp1Cert_m40_51_120 : List CertTree := [t_m40_51_120_0,t_m40_51_120_1,t_m40_51_120_2,t_m40_51_120_3,t_m40_51_120_4,t_m40_51_120_5,t_m40_51_120_6,t_m40_51_120_7,t_m40_51_120_8]

theorem checkHp1_m40_51_120 : checkKAll (-40) (131) 51 120 (Nat.land 0x1200208009001040248040000000000 (rangeMask 51 120)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_51_120 = true := by
  have hPc : (Nat.land 0x1200208009001040248040000000000 (rangeMask 51 120)) = 0x1200208009001040248000000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) = 0x1000000000000000008000000000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (-40))))) = 0x304a0190c225860a44908964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m40_51_120
  refine checkKAll_of_dirs (cs1 := [t_m40_51_120_5,t_m40_51_120_6,t_m40_51_120_7,t_m40_51_120_8]) (aBits := [54,57,66,72,84]) (bBits := [87,99,105,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m40_51_120_0 ?_; refine checkKDirList_cons_tree ct_m40_51_120_1 ?_; refine checkKDirList_cons_tree ct_m40_51_120_2 ?_; refine checkKDirList_cons_tree ct_m40_51_120_3 ?_; refine checkKDirList_cons_tree ct_m40_51_120_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m40_51_120_5 ?_; refine checkKDirList_cons_tree ct_m40_51_120_6 ?_; refine checkKDirList_cons_tree ct_m40_51_120_7 ?_; refine checkKDirList_cons_tree ct_m40_51_120_8 ?_; rfl

def hp0Cert_m40_51 : List (List CertTree) := [hp1Cert_m40_51_84,hp1Cert_m40_51_87,hp1Cert_m40_51_99,hp1Cert_m40_51_105,hp1Cert_m40_51_117,hp1Cert_m40_51_120]

theorem checkHp0_m40_51 : checkHp0Cert (-40) 0x1200208009001040248040000000000 51 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [54,57,66,72,84,87,99,105,117,120] hp0Cert_m40_51 = true := by
  unfold hp0Cert_m40_51
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_51_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_51_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_51_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_51_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_51_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_51_120 ?_
  rfl

def hp1Cert_m40_54_84 : List CertTree :=
[(B 0x5d5b43403f3d3a3731302b 66 (P 0x8e887e7b7675615a4b4945) (P 0x6058887f7e7b615a5549)),(P 0x5a55524e48464543),(X 0x5e554e48464543 (LeafCert.neither [47,51] [(39,[(-37,-1),(-25,-1)]),(21,[(-45,-1),(-37,1)]),(17,[(-45,1)])] [47,51] [[(17,-1),(21,1),(29,1),(35,-1),(39,2),(47,1),(57,1),(59,1),(65,1),(77,1),(81,-1)],[(17,1),(29,-1),(35,1),(39,-1),(51,1),(57,-1),(59,-1),(81,1)]] 0x20020008808000200000 1 []))]

theorem checkHp1_m40_54_84 : checkKAll (-40) (98) 54 84 (Nat.land 0x1200208009001040248040000000000 (rangeMask 54 84)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_54_84 = true := by rfl

def hp1Cert_m40_54_87 : List CertTree :=
[(P 0x55544e3c37),(B 0x615d524e463f3c37 57 (P 0x5857554c48453d3a) D),(B 0x855d5b4842403f3d3c 66 (P 0x4e43) (P 0x8160555443))]

theorem checkHp1_m40_54_87 : checkKAll (-40) (101) 54 87 (Nat.land 0x1200208009001040248040000000000 (rangeMask 54 87)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_54_87 = true := by rfl

def hp1Cert_m40_54_99 : List CertTree :=
[(B 0x5e5b5855494643403d3a39373634 66 (P 0x5a) (P 0x608b5a)),(B 0x8d635a575552494643403f3734 72 (P 0x64605d4f39) (P 0x544839)),(B 0x5448887c5d58574f4b46403a 66 D (K 0)),(B 0x5d4e403f3a 66 (P 0x817673605e5b5a555237) (B 0x5b554937 72 (K 0x544645423d39) (X 0x8558463d39 (LeafCert.inExtraNotLoss 0x100020040008800000200000 1 [(-67,1),(-37,-2)])))),(B 0x403f3734 84 (P 0x756f5e5d3a) (B 0x8d84815e5b554c453a36 72 D (K 0x4f4239)))]

theorem checkHp1_m40_54_99 : checkKAll (-40) (113) 54 99 (Nat.land 0x1200208009001040248040000000000 (rangeMask 54 99)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_54_99 = true := by rfl

def hp1Cert_m40_54_105 : List CertTree :=
[(B 0x403a37312e2b28251c19 66 (P 0x8d875a4c4b463f3c1e) (B 0x43 99 (P 0x6d605e5a3f3c3618) (B 0x3d2d1b 84 (B 0x9a4e 72 (P 0x4f4b45423f) (P 0x605d5b5a5855524c4b36)) D))),(B 0x5b5a4b43403f3d 72 (P 0x54) (P 0x645e)),(P 0x4e4b),(P 0x5a55524e4c4b43403f3d3a3736312e2d2b2a28),(P 0x4e4b),(B 0x52403f3d3a37 72 (P 0x4f4e42) (P 0x615e5b5a4f48))]

theorem checkHp1_m40_54_105 : checkKAll (-40) (119) 54 105 (Nat.land 0x1200208009001040248040000000000 (rangeMask 54 105)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_54_105 = true := by rfl

def hp1Cert_m40_54_117 : List CertTree :=
[(B 0x6f5e584f4c4946403d3a3736312e2b282724221f1e 72 (B 0x60 99 (P 0x30) (P 0x4b39)) (P 0x60)),(B 0x935a4e4b464342403f3c36 72 (B 0x64 87 D (B 0 84 (P 0x48) (P 0x5e))) (P 0x6a64)),(B 0x6454978d88574f48464540393631 66 (P 0x4e3f) (P 0x4e4b)),(P 0x463a),(P 0x463a),(B 0x6454978d888584574f4840393631 66 (P 0x4e3f) (P 0x4e4b)),(B 0x938b5a4e4b464342403c36 72 (P 0x54) (B 0 84 (P 0x5d55) (B 0 87 (P 0x49) (P 0x5449))))]

theorem checkHp1_m40_54_117 : checkKAll (-40) (131) 54 117 (Nat.land 0x1200208009001040248040000000000 (rangeMask 54 117)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_54_117 = true := by rfl

def hp1Cert_m40_54_120 : List CertTree :=
[(P 0x605e5b58554c494643403d3a3934312e2b282724),(B 0x3431281f 57 (P 0x54524f48403c36) (B 0x52402b2a 105 (P 0x57554b49463d3a372d21) (B 0x615a4b3c2d21 84 (B 0x36 72 (B 0x4e24 99 (P 0x3d3a3027) (P 0x60544827)) (P 0x4c46423a24)) (B 0x4c463630 99 (B 0x3d27 87 (P 0x3f33) (P 0x3f33)) (P 0x54483d27))))),(B 0x5234312d28 57 (P 0x584c46433d3a3936) (B 0x6143402b 99 (P 0x4b48453d3327) (B 0x553d 87 (P 0x4e45) (B 0 84 (X 0x72645e54463c36 LeafCert.inExtraK0) (K 0x7260544e4c463c))))),(P 0x88816446875e5b58947655523c3a3431),(B 0x8d55524f3a34312d28 57 (P 0x36) (P 0x8261584b43402b)),(B 0x499f5a3c3a3734312d28 57 D (B 0x64555243403d 99 (P 0x4527) (B 0x633f 84 (P 0x3630) (P 0x4530)))),(B 0x40312b282724 66 (B 0x523c363433302d2a 99 (P 0x544e4b3f) (P 0x544e4b45)) (P 0x5d4e4b423f3c9d9a979461524334))]

theorem checkHp1_m40_54_120 : checkKAll (-40) (134) 54 120 (Nat.land 0x1200208009001040248040000000000 (rangeMask 54 120)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_54_120 = true := by rfl

def hp0Cert_m40_54 : List (List CertTree) := [hp1Cert_m40_54_84,hp1Cert_m40_54_87,hp1Cert_m40_54_99,hp1Cert_m40_54_105,hp1Cert_m40_54_117,hp1Cert_m40_54_120]

theorem checkHp0_m40_54 : checkHp0Cert (-40) 0x1200208009001040248040000000000 54 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [57,66,72,84,87,99,105,117,120] hp0Cert_m40_54 = true := by
  unfold hp0Cert_m40_54
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_54_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_54_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_54_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_54_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_54_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_54_120 ?_
  rfl

def hp1Cert_m40_57_84 : List CertTree :=
[(P 0x7c6458817e5e877b7673615d5b5a554b45403d3c3a34),(P 0x5b58524b494846434240)]

theorem checkHp1_m40_57_84 : checkKAll (-40) (101) 57 84 (Nat.land 0x1200208009001040248040000000000 (rangeMask 57 84)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_57_84 = true := by rfl

def hp1Cert_m40_57_87 : List CertTree :=
[(B 0x5b4845 66 (B 0x815d55544c 72 (P 0x4f) (P 0x4f)) (P 0x61605d58554c49))]

theorem checkHp1_m40_57_87 : checkKAll (-40) (104) 57 87 (Nat.land 0x1200208009001040248040000000000 (rangeMask 57 87)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_57_87 = true := by rfl

def hp1Cert_m40_57_99 : List CertTree :=
[(B 0x5a4b362e2b 87 (B 0x5d55544948464240372d 84 (P 0x4c) (B 0 72 (P 0x43) (X 0 LeafCert.inExtraK0))) (B 0x736140 72 (P 0x8785605552494839) (B 0x645239 84 (P 0x4f46453c3a30) (P 0x766c635d554c4643423c3a)))),(K 0x5857544f4e4c4946454342403d3c3a393433),(P 0x5b5857544f4e4c4946454342403d3c3a39363433),(B 0x5e5d55544e484542 84 (B 0x5b 72 (P 0x4c) (X 0 LeafCert.inExtraK0)) (P 0x5b))]

theorem checkHp1_m40_57_99 : checkKAll (-40) (116) 57 99 (Nat.land 0x1200208009001040248040000000000 (rangeMask 57 99)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_57_99 = true := by rfl

def hp1Cert_m40_57_105 : List CertTree :=
[(B 0x4b463a37342e2d2b251f 87 (P 0x5a555442403c3927) (B 0x8e63605e5b584c8d877b615a5540 84 (P 0x30) D)),(B 0x7b5a524b46423d3a 84 (P 0x4e493f) D),(P 0x5a584e4b4948464542403f3d3a39373433302e2d2b),(P 0x4e4c4b484642403d),(B 0x3f3a393634211f1c 87 (P 0x5a544842403c) (B 0x40 66 (P 0x5a554b463c37) (B 0x888261463c37 72 (P 0x4c3d) (P 0x5e5d57523d))))]

theorem checkHp1_m40_57_105 : checkKAll (-40) (122) 57 105 (Nat.land 0x1200208009001040248040000000000 (rangeMask 57 105)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_57_105 = true := by rfl

def hp1Cert_m40_57_117 : List CertTree :=
[(B 0x4036342e2b 105 (P 0x57544b423f3c3937) (B 0x90877b5a37 87 (P 0x8278756c6160) (B 0 72 (P 0x4b49483930) (B 0x493930 84 (P 0x554e423c) (B 0x5b423c 99 (X 0x4b LeafCert.inExtraK0) D))))),(P 0x76605e4f48434039373634),(P 0x48),(P 0x4b49464543403d3a39373634),(P 0x4f4b4843403f39)]

theorem checkHp1_m40_57_117 : checkKAll (-40) (134) 57 117 (Nat.land 0x1200208009001040248040000000000 (rangeMask 57 117)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_57_117 = true := by rfl

def hp1Cert_m40_57_120 : List CertTree :=
[(B 0x2d2a282421 84 (P 0x72615d5b524c49463d9c96934f403a9f4e31) (B 0x4e3c 87 (B 0x559f635d524c484291544b3f33 72 D (B 0 99 (P 0x34) (B 0 105 D (K 0)))) (B 0 99 (P 0x55524c4b484542403936332b) (P 0x57524f87605d5b55544c4940342b)))),(B 0x4b423c39373330 87 (P 0x48403d) (B 0x87524c3d 84 (P 0x4f4e) (P 0x6463))),(P 0x45403d),(P 0x544b4842403f3d3c3937),(B 0x4b453936332d 87 (P 0x544e48424037) (B 0x8d4037 72 (P 0x645d5249) (B 0x4942 84 (P 0x3a) (X 0x5e584843 LeafCert.inExtraK0)))),(B 0x4b423c39373330 84 (P 0x4f4e3a) (P 0x8263574f4e)),(P 0x3a3927)]

theorem checkHp1_m40_57_120 : checkKAll (-40) (137) 57 120 (Nat.land 0x1200208009001040248040000000000 (rangeMask 57 120)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (-40))))) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) hp1Cert_m40_57_120 = true := by rfl

def hp0Cert_m40_57 : List (List CertTree) := [hp1Cert_m40_57_84,hp1Cert_m40_57_87,hp1Cert_m40_57_99,hp1Cert_m40_57_105,hp1Cert_m40_57_117,hp1Cert_m40_57_120]

theorem checkHp0_m40_57 : checkHp0Cert (-40) 0x1200208009001040248040000000000 57 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [66,72,84,87,99,105,117,120] hp0Cert_m40_57 = true := by
  unfold hp0Cert_m40_57
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_57_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_57_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_57_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_57_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_57_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m40_57_120 ?_
  rfl

def hp0Cert_m40_66 : List (List CertTree) :=
[[(X 0x48887264605e5d5b5a57524e4c4946433d3c3a3937363433 LeafCert.inExtraK0)],[(B 0x6f64615d5a57554c4b4946 72 D (P 0x48))],[(B 0x5a46433d3c3a 84 (P 0x7e5d5b574f4e42) (P 0x7c787364605d4f4c42)),(P 0x635d5b5a5855524f4b4948464543),(P 0x5755524e4b)],[(B 0x6057888764635d5a4b48463f 87 (P 0x52) (B 0 84 (P 0x49) D)),(B 0x935b554b46423c3a34 72 (P 0x4f4c) (K 0x5d5a5857544c4845433f3d)),(B 0x97935b554b46453c3a34 72 (P 0x4f4c) D),(B 0x886463605d5a4b4846433f 87 (P 0x52) (P 0x5e57))],[(P 0x5a544e4b45423f),(P 0x524f4e4b49),(P 0x524f4e4b49),(P 0x765a574e4342)],[(B 0x3d3a37342e2b2a2825 105 (B 0x644b432d 99 (P 0x5884785d5a3c39) (B 0x39 84 (P 0x544f4e48423c) (P 0x5e5a4f4846))) (B 0x5a4c4b433c2d 84 (B 0x78644e4630 87 D (P 0x766157)) (P 0x524e4630))),(B 0x8252887b645a4e4b463c3a373431 87 D (B 0x5b 99 D (P 0x6049))),(P 0x54524c4b484642403f3d3c3a37),(P 0x605e5755544c4b484642403f3d3c3a37),(B 0x644643342e 84 (B 0x5a4e4845423c3a 99 (B 0x4b 87 (K 0) (P 0x3d)) (P 0x5e4f)) (P 0x524f4e453a30)),(P 0x5d5a574e4b4845423f3c)]]

theorem checkHp0_m40_66 : checkHp0Cert (-40) 0x1200208009001040248040000000000 66 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [72,84,87,99,105,117,120] hp0Cert_m40_66 = true := by rfl

def hp0Cert_m40_72 : List (List CertTree) :=
[[],[(K 0x645e5d58575554524f362a)],[(K 0x736463605e5b5554524f3f3d3c3a39373433),(K 0x635e5b58575554524f4b484543423d3c3a39373433)],[(B 0x8763605d5a574f4e4b4846423f 87 (P 0x403d) (P 0x58553d)),(B 0x605a48423f3c39332e2d 87 (P 0x847b786f63615d5734) (P 0x5d58524f4c49403d34))],[(P 0x6463605e5a57544e4b484543423f3937363330),(P 0x6d676461544e4845433f),(P 0x7c78605855544f4b48454342),(P 0x7b6f6463605e5a57544e4b48423f3937363330)],[(B 0x7864605e5b4f4e4c46433d3c3a3734 99 D (P 0x4839)),(P 0x4543423d3c3a3734),(P 0x544f4c4b43423d3a),(P 0x4543423d3c3a3734),(P 0x5d5a4e4b484543423634)]]

theorem checkHp0_m40_72 : checkHp0Cert (-40) 0x1200208009001040248040000000000 72 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [84,87,99,105,117,120] hp0Cert_m40_72 = true := by rfl

def hp0Cert_m40_84 : List (List CertTree) :=
[[],[(K 0x64605e5d58575554524f423d3c3a39373634)],[(B 0x605d7673615a524b4543423a3733 99 (X 0x847b645b58554c LeafCert.inExtraK0) (P 0x58554f4c3d34)),(P 0x635e5d5a57555452)],[(P 0x6f6c6463605d5a57544e4b48453f3d3c),(P 0x766463605e5d58574f4e4c4b),(P 0x5b5a54524f4e4b)],[(B 0x605d54524e4b484543423f3d3c 105 (B 0x49 99 (P 0x46) (X 0 LeafCert.inExtraK0)) (P 0x5849)),(P 0x5755544f4e4b48),(B 0x6d5e57544f4e4b48 87 (P 0x49) (P 0x4c49)),(P 0x6c63605d57524e4b484543423f3d3c)]]

theorem checkHp0_m40_84 : checkHp0Cert (-40) 0x1200208009001040248040000000000 84 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [87,99,105,117,120] hp0Cert_m40_84 = true := by rfl

def hp0Cert_m40_87 : List (List CertTree) :=
[[],[(P 0x605e5d5b5a)],[(P 0x605e585554524f4e4b4948)],[(P 0x73635e5d5554524e4c4b49464340),(P 0x5b5857524e4c4b46),(P 0x726f6c6463605d5a574e4b48423f3d3c)]]

theorem checkHp0_m40_87 : checkHp0Cert (-40) 0x1200208009001040248040000000000 87 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [99,105,117,120] hp0Cert_m40_87 = true := by rfl

def hp0Cert_m40_99 : List (List CertTree) :=
[[],[(P 0x5e5d5b524e)],[]]

theorem checkHp0_m40_99 : checkHp0Cert (-40) 0x1200208009001040248040000000000 99 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [105,117,120] hp0Cert_m40_99 = true := by rfl

def hp0Cert_m40_105 : List (List CertTree) :=
[[(P 0x5e5d5b5a5857524f4c4b4948)]]

theorem checkHp0_m40_105 : checkHp0Cert (-40) 0x1200208009001040248040000000000 105 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [117,120] hp0Cert_m40_105 = true := by rfl

def hp0Cert_m40_117 : List (List CertTree) :=
[[]]

theorem checkHp0_m40_117 : checkHp0Cert (-40) 0x1200208009001040248040000000000 117 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [120] hp0Cert_m40_117 = true := by rfl

def hp0Cert_m40_120 : List (List CertTree) :=
[]

theorem checkHp0_m40_120 : checkHp0Cert (-40) 0x1200208009001040248040000000000 120 (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) [] hp0Cert_m40_120 = true := by rfl

def treeCert_m40 : List (List (List CertTree)) := [hp0Cert_m40_42,hp0Cert_m40_51,hp0Cert_m40_54,hp0Cert_m40_57,hp0Cert_m40_66,hp0Cert_m40_72,hp0Cert_m40_84,hp0Cert_m40_87,hp0Cert_m40_99,hp0Cert_m40_105,hp0Cert_m40_117,hp0Cert_m40_120]

theorem checkTree_m40 : checkForSCert (-40) (inExtraK0 (-40)) (inExtra (-40)) (inLoss (-40)) treeCert_m40 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-40 : Int))) = 0x1200208009001040248040000000000 := by rfl
  have hA : (Nat.land 0x1200208009001040248040000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200208009001040248040000000000 = [42,51,54,57,66,72,84,87,99,105,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m40
  refine checkForSCertLoop_cons checkHp0_m40_42 ?_
  refine checkForSCertLoop_cons checkHp0_m40_51 ?_
  refine checkForSCertLoop_cons checkHp0_m40_54 ?_
  refine checkForSCertLoop_cons checkHp0_m40_57 ?_
  refine checkForSCertLoop_cons checkHp0_m40_66 ?_
  refine checkForSCertLoop_cons checkHp0_m40_72 ?_
  refine checkForSCertLoop_cons checkHp0_m40_84 ?_
  refine checkForSCertLoop_cons checkHp0_m40_87 ?_
  refine checkForSCertLoop_cons checkHp0_m40_99 ?_
  refine checkForSCertLoop_cons checkHp0_m40_105 ?_
  refine checkForSCertLoop_cons checkHp0_m40_117 ?_
  refine checkForSCertLoop_cons checkHp0_m40_120 ?_
  rfl

def hp1Cert_m39_44_60 : List CertTree :=
[(P 0x5e)]

theorem checkHp1_m39_44_60 : checkKAll (-39) (65) 44 60 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 60)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 60)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_60 = true := by rfl

def hp1Cert_m39_44_65 : List CertTree :=
[(P 0x534f4c4b)]

theorem checkHp1_m39_44_65 : checkKAll (-39) (70) 44 65 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 65)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 65)) (peelOutside (70) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 65)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_65 = true := by rfl

def hp1Cert_m39_44_71 : List CertTree :=
[(P 0x5b57),(P 0x594d4c4b),(P 0x6457)]

theorem checkHp1_m39_44_71 : checkKAll (-39) (76) 44 71 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 71)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 71)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 71)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_71 = true := by rfl

def hp1Cert_m39_44_74 : List CertTree :=
[(B 0x554c498e757060514f48454443403c 60 (P 0x4b) D),(P 0x605d5a564f4d4c),(P 0x46454443403d3c),(B 0x6256504f484544 60 (P 0x5a4b) D)]

theorem checkHp1_m39_44_74 : checkKAll (-39) (79) 44 74 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 74)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 74)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_74 = true := by rfl

def hp1Cert_m39_44_86 : List CertTree :=
[(B 0x65514a48453c3a38 60 (P 0x4d4641) D),(B 0x534d4c4b4a48454443 65 (X 0x46 LeafCert.inExtraK0) (P 0x5646)),(B 0x5956504f4a4540 60 (P 0x4d413e) D),(P 0x706b624a49484543)]

theorem checkHp1_m39_44_86 : checkKAll (-39) (91) 44 86 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 86)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 86)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_86 = true := by rfl

def hp1Cert_m39_44_96 : List CertTree :=
[(B 0x5d4e433a393634332e 60 (B 0x64615f5347 65 D (P 0x463c)) D),(B 0x5c48474339 74 (P 0x453d) (B 0x80645a584c3d 65 (P 0x46) (B 0x3c 71 (P 0x40) (K 0)))),(B 0x4a48433938363433 60 (B 0x645c4741 65 (B 0x8f5b5646 71 (P 0x40) (B 0 74 (P 0x3d) (X 0 LeafCert.inExtraK0))) (P 0x564b463c)) D)]

theorem checkHp1_m39_44_96 : checkKAll (-39) (101) 44 96 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 96)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 96)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_96 = true := by rfl

def hp1Cert_m39_44_105 : List CertTree :=
[(B 0x94885d4e49453f3a34 60 (P 0x4d3d) D),(P 0x80605d5c5a5853514745433f3e37363430),(B 0x3f 60 (P 0x4d4746433e3d) D)]

theorem checkHp1_m39_44_105 : checkKAll (-39) (110) 44 105 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 105)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_105 = true := by rfl

def hp1Cert_m39_44_110 : List CertTree :=
[(P 0x61538882514f4542413a343231),(P 0x4b4441),(B 0x413c3a 60 (P 0x5c534b3e3d38) D),(P 0x6545413f3231)]

theorem checkHp1_m39_44_110 : checkKAll (-39) (115) 44 110 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 110)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_110 = true := by rfl

def hp1Cert_m39_44_116 : List CertTree :=
[(B 0x453b2e2c27 60 (P 0x3e3a383736322f) D),(B 0x5f5d533b3836322f2c 50 (P 0x4443423e29) (B 0x3e342d 74 (P 0x807f766f69634d45) (B 0x4d45 71 (P 0x432e) (B 0 86 (P 0x31) (B 0 65 (P 0x463d) (B 0x28 96 (X 0x3c3727 (LeafCert.inExtraNotLoss 0x80000c000040008000840004000 1 [(-50,-2)])) (K 0x4b473c3727))))))),(B 0x955f3f3b302c2a221f 71 (P 0x39342d) (P 0x504f40)),(B 0x47443b3a342e2c2b27 60 (P 0x4b4038373632) D)]

theorem checkHp1_m39_44_116 : checkKAll (-39) (121) 44 116 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 116)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 116)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_116 = true := by rfl

def hp1Cert_m39_44_119 : List CertTree :=
[(B 0x4e4a3b35312927 60 (P 0x43413c322f) D),(P 0x80605f5c595347433b38363534322f2d29282322),(B 0x947a625d594a433f3b3835302d292822211f 60 (P 0x2f) D),(B 0x4a43413c3b3a35312e2b29272522201f1e 60 (P 0x2f) D),(B 0x62594a3e3b352c1715 60 (P 0x5e5c2daca9975f5d5338322f2320) D)]

theorem checkHp1_m39_44_119 : checkKAll (-39) (124) 44 119 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 119)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 119)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_119 = true := by rfl

def hp1Cert_m39_44_120 : List CertTree :=
[(B 0x97945d4e45423a31302725 65 (P 0x643d) (P 0x64573d)),(P 0x3e3d3a38373431302f),(B 0x885f5d5845 86 (P 0x4140) (P 0x56554948)),(P 0x4543423c),(P 0x43423d),(P 0x4842403c),(P 0x514b4845423c36333130),(P 0x573a373432313029),(P 0x5d453b302c2723),(P 0x87624a4535313029272120)]

theorem checkHp1_m39_44_120 : checkKAll (-39) (125) 44 120 (Nat.land 0x1904201004004821004100000000000 (rangeMask 44 120)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 120)) (-39))))) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) hp1Cert_m39_44_120 = true := by rfl

def hp0Cert_m39_44 : List (List CertTree) := [hp1Cert_m39_44_60,hp1Cert_m39_44_65,hp1Cert_m39_44_71,hp1Cert_m39_44_74,hp1Cert_m39_44_86,hp1Cert_m39_44_96,hp1Cert_m39_44_105,hp1Cert_m39_44_110,hp1Cert_m39_44_116,hp1Cert_m39_44_119,hp1Cert_m39_44_120]

theorem checkHp0_m39_44 : checkHp0Cert (-39) 0x1904201004004821004100000000000 44 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [50,60,65,71,74,86,96,105,110,116,119,120] hp0Cert_m39_44 = true := by
  unfold hp0Cert_m39_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_119 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m39_44_120 ?_
  rfl

def hp0Cert_m39_50 : List (List CertTree) :=
[[],[(P 0x5f53514746)],[(P 0x64615e5d5b5951504f4b49474342403d3c)],[(P 0x4340),(B 0x656356504f44403c 60 (P 0x3e) D)],[],[(P 0x4746454341402f2e2d2827),(B 0x5d45423c3a3937362e2d 60 (P 0x443e3d) D),(P 0x655551504e4745),(P 0x4b)],[(P 0x5a58534e4d494743413f3d3a38),(P 0x584943948f635d5c5a4e45403f363330)],[(P 0x5a58534e4b444342413e3c3a383433),(B 0x5d58534e4944433f3e3a34332e 60 (P 0x413832) D)],[(P 0x4b464240),(P 0x644d49438d874f473b3a3431)],[(P 0x4e4d4a4947423b3a),(B 0x594e4a3b3a3529252422201c1b 60 (P 0x382f1a) D),(B 0x4a3e3b35312d29 60 (P 0x34332f) D)],[(P 0x4e4c494443413e3d3a383432302f2e2d2823211f1b),(B 0x6e5f4e302d25211f 60 (P 0x464342322e2824) (B 0x4b439d9791644d28 86 (P 0x31) (P 0x4633))),(B 0x3a34a68957554e39302e2d2b28 65 D (P 0x7f726563605143)),(P 0x57544f4e48454240343330),(P 0x3f),(P 0x57544f4e48454240343330),(B 0x6e5f574e343025211f 60 (P 0x464342322824) (B 0x4b439d914d28 71 (P 0x6765554239) (P 0x9e73645a494224))),(B 0x519e945f5d574e4d4442413e3a32302e2524211f1b 96 D (B 0x53 74 D (B 0x3c 65 D (B 0 86 D (B 0 105 D (K 0)))))),(P 0x5d423b3a3431302d2c2321),(B 0x4e4a35302921201c1b171612 60 (B 0x53483a382f2d1a 71 (P 0x37) (P 0x574c4342)) (P 0x75625f5d59443b38))]]

theorem checkHp0_m39_50 : checkHp0Cert (-39) 0x1904201004004821004100000000000 50 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [60,65,71,74,86,96,105,110,116,119,120] hp0Cert_m39_50 = true := by rfl

def hp0Cert_m39_60 : List (List CertTree) :=
[[],[],[(P 0x5f4341)],[(B 0x645c5a585653514b4a47 71 (P 0x4c) (B 0 74 D (X 0 LeafCert.inExtraK0))),(P 0x50),(P 0x6261585655534f3332)],[(B 0x64605c58534b484744403e3d 86 (B 0x5141 71 (P 0x42) (B 0 74 D (X 0 LeafCert.inExtraK0))) (P 0x514c41)),(K 0x5a534f4d4c4b484746),(P 0x514b474644)],[(P 0x7564625f5d5c5853494744433f3e3d38),(P 0x5c4d4b49464443),(P 0x514d4b4947464543423f3e3d),(P 0x484746444342)],[(P 0x5f5d534d4b49444342413e3d3c3a38),(P 0x4d),(P 0x483f3e),(P 0x4d),(P 0x5f5d534d4b49444342413e3d3c3a38)],[(B 0x403b3834322f2c2a 110 (P 0x4229) (B 0x443e 74 (P 0x4c42) (B 0x5a4d31 96 (P 0x5c5b4c4b3c) (B 0x604c47423c37 86 D (P 0x3d))))),(P 0x393834322f),(B 0x7e696354403e3b38343332 86 D (B 0x61553d 71 (P 0x3c) (B 0 96 (K 0x4737) (K 0x4737)))),(P 0x41403f3e),(B 0x605c5b5a4b4644403e3b3938 71 D (B 0x61 86 D (K 0))),(P 0x504c4946444342403e3b3834322f),(B 0x8d534f4d474440 86 (P 0x51) (P 0x5655))],[(B 0x49473b383534312f2a 110 (P 0x534a444241) (P 0x56534a3229)),(P 0x4d4a4844),(P 0x4d4c4b4a4746433d3c3b38353432312f),(P 0x7065635c544c4a47433d3c38),(P 0x4d4c4b4a4746433d3c3b38353432312f),(P 0x605c59584d4a4443413d3b3837353432312f),(B 0x5c5958534a43403e3b383534322f2c 65 (P 0x51) (P 0x49))],[(P 0x534e494744433e),(P 0x4d494443),(P 0x4947),(P 0x4e49444342),(P 0x574d80534e4a48443a)]]

theorem checkHp0_m39_60 : checkHp0Cert (-39) 0x1904201004004821004100000000000 60 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [65,71,74,86,96,105,110,116,119,120] hp0Cert_m39_60 = true := by rfl

def hp0Cert_m39_65 : List (List CertTree) :=
[[(B 0xa35d574e3a3934302e2b2a25 105 (P 0x65645f5a43422d) (B 0x807664585143422d 96 (P 0x56) (P 0x5a4f))),(P 0x58574c8b827e625d5a514e453a3331302d2a),(P 0x7f755e5d595855514a484643413c3a),(P 0x3e3d3c),(P 0x8582806f65645f5d5a57504e43423a34302e),(P 0x5f5d5857534e4d4943413e3a3432302a29),(P 0x5d4d473b3a38),(P 0x75625f5d594e4a3b3835302a292120)]]

theorem checkHp0_m39_65 : checkHp0Cert (-39) 0x1904201004004821004100000000000 65 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [71,74,86,96,105,110,116,119,120] hp0Cert_m39_65 = true := by rfl

def hp0Cert_m39_71 : List (List CertTree) :=
[[(P 0x5e57544e45403d3c3a39),(P 0x5c584c4b4643423a393734),(P 0x544f4e494843423d),(P 0x5c584c4b46433a393734),(P 0x38372c2b),(P 0x75645d5958574e49443b3a39383531302e2d2b29)]]

theorem checkHp0_m39_71 : checkHp0Cert (-39) 0x1904201004004821004100000000000 71 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [74,86,96,105,110,116,119,120] hp0Cert_m39_71 = true := by rfl

def hp0Cert_m39_74 : List (List CertTree) :=
[[(P 0x554e4c4a494845423f3d3c3a),(P 0x4b),(P 0x474645423d3c3a),(B 0x574e4c46454340 105 D (B 0x42 96 D (B 0x53 86 D (K 0)))),(P 0x5d575551494543423b3a),(P 0x625d57554e4a45434235)]]

theorem checkHp0_m39_74 : checkHp0Cert (-39) 0x1904201004004821004100000000000 74 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [86,96,105,110,116,119,120] hp0Cert_m39_74 = true := by rfl

def hp0Cert_m39_86 : List (List CertTree) :=
[[(P 0x47433f3e),(P 0x4d4c4b4643),(P 0x5e5d5b58534e4c4b4948433f3e),(P 0x5d55514d3b3a),(P 0x625e5d58544e4a4844433f3c3b3a3835)]]

theorem checkHp0_m39_86 : checkHp0Cert (-39) 0x1904201004004821004100000000000 86 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [96,105,110,116,119,120] hp0Cert_m39_86 = true := by rfl

def hp0Cert_m39_96 : List (List CertTree) :=
[[(P 0x5c585756)]]

theorem checkHp0_m39_96 : checkHp0Cert (-39) 0x1904201004004821004100000000000 96 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [105,110,116,119,120] hp0Cert_m39_96 = true := by rfl

def hp0Cert_m39_105 : List (List CertTree) :=
[]

theorem checkHp0_m39_105 : checkHp0Cert (-39) 0x1904201004004821004100000000000 105 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [110,116,119,120] hp0Cert_m39_105 = true := by rfl

def hp0Cert_m39_110 : List (List CertTree) :=
[[(P 0x59544e)]]

theorem checkHp0_m39_110 : checkHp0Cert (-39) 0x1904201004004821004100000000000 110 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [116,119,120] hp0Cert_m39_110 = true := by rfl

def hp0Cert_m39_116 : List (List CertTree) :=
[[]]

theorem checkHp0_m39_116 : checkHp0Cert (-39) 0x1904201004004821004100000000000 116 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [119,120] hp0Cert_m39_116 = true := by rfl

def hp0Cert_m39_119 : List (List CertTree) :=
[[]]

theorem checkHp0_m39_119 : checkHp0Cert (-39) 0x1904201004004821004100000000000 119 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [120] hp0Cert_m39_119 = true := by rfl

def hp0Cert_m39_120 : List (List CertTree) :=
[]

theorem checkHp0_m39_120 : checkHp0Cert (-39) 0x1904201004004821004100000000000 120 (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) [] hp0Cert_m39_120 = true := by rfl

def treeCert_m39 : List (List (List CertTree)) := [hp0Cert_m39_44,hp0Cert_m39_50,hp0Cert_m39_60,hp0Cert_m39_65,hp0Cert_m39_71,hp0Cert_m39_74,hp0Cert_m39_86,hp0Cert_m39_96,hp0Cert_m39_105,hp0Cert_m39_110,hp0Cert_m39_116,hp0Cert_m39_119,hp0Cert_m39_120]

theorem checkTree_m39 : checkForSCert (-39) (inExtraK0 (-39)) (inExtra (-39)) (inLoss (-39)) treeCert_m39 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-39 : Int))) = 0x1904201004004821004100000000000 := by rfl
  have hA : (Nat.land 0x1904201004004821004100000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1904201004004821004100000000000 = [44,50,60,65,71,74,86,96,105,110,116,119,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m39
  refine checkForSCertLoop_cons checkHp0_m39_44 ?_
  refine checkForSCertLoop_cons checkHp0_m39_50 ?_
  refine checkForSCertLoop_cons checkHp0_m39_60 ?_
  refine checkForSCertLoop_cons checkHp0_m39_65 ?_
  refine checkForSCertLoop_cons checkHp0_m39_71 ?_
  refine checkForSCertLoop_cons checkHp0_m39_74 ?_
  refine checkForSCertLoop_cons checkHp0_m39_86 ?_
  refine checkForSCertLoop_cons checkHp0_m39_96 ?_
  refine checkForSCertLoop_cons checkHp0_m39_105 ?_
  refine checkForSCertLoop_cons checkHp0_m39_110 ?_
  refine checkForSCertLoop_cons checkHp0_m39_116 ?_
  refine checkForSCertLoop_cons checkHp0_m39_119 ?_
  refine checkForSCertLoop_cons checkHp0_m39_120 ?_
  rfl

def hp1Cert_m37_39_42 : List CertTree :=
[]

theorem checkHp1_m37_39_42 : checkKAll (-37) (44) 39 42 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 42)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_42 = true := by rfl

def hp1Cert_m37_39_51 : List CertTree :=
[(P 0x6160)]

theorem checkHp1_m37_39_51 : checkKAll (-37) (53) 39 51 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 51)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_51 = true := by rfl

def hp1Cert_m37_39_54 : List CertTree :=
[(P 0x61605e5d)]

theorem checkHp1_m37_39_54 : checkKAll (-37) (56) 39 54 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 54)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_54 = true := by rfl

def hp1Cert_m37_39_66 : List CertTree :=
[(P 0x63615b5a5855524f4c4b49)]

theorem checkHp1_m37_39_66 : checkKAll (-37) (68) 39 66 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 66)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_66 = true := by rfl

def hp1Cert_m37_39_72 : List CertTree :=
[(P 0x66615e5b524f4c4b4946)]

theorem checkHp1_m37_39_72 : checkKAll (-37) (74) 39 72 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 72)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_72 = true := by rfl

def hp1Cert_m37_39_81 : List CertTree :=
[(B 0x5b584c4946403d3a39 72 (P 0x614b48) (P 0x5e5a4b483c))]

theorem checkHp1_m37_39_81 : checkKAll (-37) (83) 39 81 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 81)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_81 = true := by rfl

def hp1Cert_m37_39_84 : List CertTree :=
[(B 0x61584f4943403d3a39 66 (B 0x5d5b4b48 51 D (P 0x4e)) (P 0x605e885b48)),(P 0x6a665b58514f4e49464342403f3a),(B 0x4f4943403a 42 (P 0x736661604b) (B 0x8b6d615e 51 (P 0x5a5751) (B 0x8576665b 66 D (K 0)))),(P 0x4e4c49),(P 0x6f6a665b5a584f4e494643403f3a),(B 0x61584943403d3a39 72 D (B 0x5b4b 51 D (P 0x5d3f)))]

theorem checkHp1_m37_39_84 : checkKAll (-37) (86) 39 84 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 84)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_84 = true := by rfl

def hp1Cert_m37_39_87 : List CertTree :=
[(P 0x58554f4c),(B 0x75644c40 42 (P 0x5e4f45) D),(P 0x5b5a554e4c),(B 0x58554c46403a 42 (B 0x5e5b3c 51 (P 0x453f) (P 0x453f)) D),(P 0x58554f)]

theorem checkHp1_m37_39_87 : checkKAll (-37) (89) 39 87 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 87)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_87 = true := by rfl

def hp1Cert_m37_39_96 : List CertTree :=
[(B 0x34312e2b2a 87 (B 0x39373633 66 (P 0x605a514e4b45423c) (B 0x4c 72 (P 0x4f4b4845423c) (B 0x7e5a5552 54 (P 0x615e5843) (B 0 81 (P 0x5d584b) (B 0x58 84 (B 0x6361 51 (K 0) (P 0x45)) (P 0x645e4842)))))) (B 0x39372d 51 (B 0x3c3633 54 (B 0 84 (P 0x5d7f7c7666603a) (P 0x4f4c494543423f3a)) (P 0x6458524f4c494640)) (B 0 84 (B 0x423f3c3a363330 54 (P 0x4f4c494540) (P 0x58524f4c4943)) (B 0x3a 54 (B 0x58524f4c4940 81 (P 0x605e5d33) (P 0x5d5a574836)) (B 0 81 (P 0x605e5d5b58524f4c493d) (B 0x458b8273615e583633 72 (P 0x4c4946) (P 0x5d52))))))),(P 0x615d524f4c493d39373634),(P 0x4f4e4c4b49),(P 0x4b4946),(P 0x615d524f4c493d39373634),(B 0x523f3c3a37 72 (P 0x4f4c4b4946) (P 0x5a514f4b42)),(B 0x587861524f4c403c3734 66 (P 0x45) (P 0x4e))]

theorem checkHp1_m37_39_96 : checkKAll (-37) (98) 39 96 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 96)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 96)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 96)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_96 = true := by rfl

def hp1Cert_m37_39_102 : List CertTree :=
[(B 0x4936 72 (P 0x524e4845423f39) (B 0 96 (B 0x5239 66 (P 0x604f48423f) (B 0 81 (P 0x635d5a4f46) (P 0x5a554c4b46))) (B 0x81524f46403937 51 (P 0x3f) (B 0 54 (P 0x58) (B 0 87 (P 0x42) (P 0x5842)))))),(B 0x554f4c49403d3431 81 (B 0x70614b39 84 (P 0x36) (P 0x765b)) (P 0x6f66645839)),(B 0x49 66 (P 0x554e) (P 0x4e4c)),(P 0x4846),(P 0x4c4946),(B 0x5e4946 54 (P 0x706148) (P 0x857f76706140)),(P 0x75605b4f8d554c494643),(B 0x49 66 (P 0x7666554e) (P 0x4e4c)),(B 0x61524f4c49463c3734312e2d2b 72 (B 0x4b 51 (B 0x5530 84 (P 0x36) (P 0x5b51)) (P 0x665530)) (P 0x5d5b554b))]

theorem checkHp1_m37_39_102 : checkKAll (-37) (104) 39 102 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 102)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_102 = true := by rfl

def hp1Cert_m37_39_117 : List CertTree :=
[(B 0x403d3a3734312e25221f1c1b19 102 (P 0x6a64615e5b5855524f4c4946) (B 0x24 54 (P 0x584f4c4946362a) (B 0x4c4921 51 (B 0x4636302a 87 D (P 0x4f42)) (B 0x461e 81 (P 0x7672706f64) (B 0 96 (P 0xa661523c392a) (B 0x524f2a27 66 (P 0x423f2d) (B 0x5d 87 (P 0x42) (P 0x5842)))))))),(B 0x4c46403d3a363431 96 (B 0x6139 54 D (B 0 66 D (B 0 72 (B 0 81 D (B 0 84 (B 0 87 D (B 0 102 D (K 0))) (P 0x45))) (P 0x5a)))) (P 0x4f39)),(P 0x5e5b584f4c4946403d3a3734312e2a252422),(P 0x40),(P 0x403f3d3a393734),(P 0x3c3a3937),(P 0x403f3d3a393734),(P 0x4e4c403d3a39373431),(B 0x614f4c463d3a393734312e2a 81 (P 0x5849) (P 0x3c)),(P 0x5e5b584f4c4946403d3a3734312e2a252422)]

theorem checkHp1_m37_39_117 : checkKAll (-37) (119) 39 117 (Nat.land 0x200041009201040048048000000000 (rangeMask 39 117)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_39_117 = true := by rfl

def hp0Cert_m37_39 : List (List CertTree) := [hp1Cert_m37_39_42,hp1Cert_m37_39_51,hp1Cert_m37_39_54,hp1Cert_m37_39_66,hp1Cert_m37_39_72,hp1Cert_m37_39_81,hp1Cert_m37_39_84,hp1Cert_m37_39_87,hp1Cert_m37_39_96,hp1Cert_m37_39_102,hp1Cert_m37_39_117]

theorem checkHp0_m37_39 : checkHp0Cert (-37) 0x200041009201040048048000000000 39 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [42,51,54,66,72,81,84,87,96,102,117] hp0Cert_m37_39 = true := by
  unfold hp0Cert_m37_39
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_39_117 ?_
  rfl

def hp1Cert_m37_42_51 : List CertTree :=
[]

theorem checkHp1_m37_42_51 : checkKAll (-37) (56) 42 51 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 51)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_51 = true := by rfl

def hp1Cert_m37_42_54 : List CertTree :=
[]

theorem checkHp1_m37_42_54 : checkKAll (-37) (59) 42 54 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 54)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 54)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_54 = true := by rfl

def hp1Cert_m37_42_66 : List CertTree :=
[(P 0x64605e5b5a5552)]

theorem checkHp1_m37_42_66 : checkKAll (-37) (71) 42 66 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_66 = true := by rfl

def hp1Cert_m37_42_72 : List CertTree :=
[(P 0x63615e5857524f4c4b46),(P 0x58),(P 0x5e585552)]

theorem checkHp1_m37_42_72 : checkKAll (-37) (77) 42 72 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_72 = true := by rfl

def hp1Cert_m37_42_81 : List CertTree :=
[(P 0x64605a514f4e4b48),(B 0x615b574f874c494843 51 D (P 0x64604b)),(B 0x7e765e5d5a4c4b48 51 D (P 0x55)),(P 0x7e605a57514e4b48)]

theorem checkHp1_m37_42_81 : checkKAll (-37) (86) 42 81 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 81)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_81 = true := by rfl

def hp1Cert_m37_42_84 : List CertTree :=
[(B 0x52433d3a37363431 66 (P 0x605e5b5a57554e4539) (B 0x6664815e5b57553f 54 (B 0x4842 72 (P 0x45) (P 0x33)) (B 0x6348 72 D (K 0)))),(P 0x7064635e58524f4c4b4843423d3c3a373634),(P 0x4e4c4b),(B 0x58524f4c4b4843423d3c3a373634 66 (P 0x39) (P 0x5d513f)),(P 0x5b584f4c4b)]

theorem checkHp1_m37_42_84 : checkKAll (-37) (89) 42 84 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 84)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_84 = true := by rfl

def hp1Cert_m37_42_87 : List CertTree :=
[(B 0x5e5249403f3d37 54 (P 0x58514e484339) (B 0x72646160584843 66 D (B 0 72 D (K 0)))),(P 0x58514e4b494845),(P 0x574f4e4c4b494843),(P 0x645e5b5a554f4e49484643403f3d),(B 0x423f 54 (B 0x4943 51 (P 0x88645d4e40) (B 0x4540 72 (P 0x554f4b46) (P 0x615e5b584b))) (P 0x587e7872615e494843)),(B 0x5e5b5855524943403d3a373431 81 (P 0x6142) (B 0x6133 51 D (B 0x6436 66 (P 0x5a48) (P 0x5745))))]

theorem checkHp1_m37_42_87 : checkKAll (-37) (92) 42 87 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_87 = true := by rfl

def hp1Cert_m37_42_96 : List CertTree :=
[(P 0x5b5a574b48887c524e403f3c39),(P 0x6966615e574f4096524c48433d3a3934),(B 0x5d523d3c39 54 (P 0x75726642) (B 0x615748 51 (P 0x5a4b40) (B 0x5e40 66 (B 0x5a4b 72 (P 0x64) (P 0x46)) (P 0x815b55)))),(P 0x6966615e4f409681575248433d3a3934),(P 0x5b5a574b48887c524e403f3c39)]

theorem checkHp1_m37_42_96 : checkKAll (-37) (101) 42 96 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 96)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_96 = true := by rfl

def t_m37_42_102_0 : CertTree := (B 0x2e28221f 54 (B 0x97423f3c3934332a21 84 (P 0x5d5a57514e45) (B 0x433a 72 (P 0x5752514e45) (P 0x60585752))) (B 0x34 81 (B 0x61554f4c499c938d8a463d332a 84 (P 0x9d605e) (P 0x4830)) (B 0 84 (B 0x5243 66 (B 0x48429a3930 87 (P 0x5857514e453f3c37) (P 0x5a575551494037)) (B 0 87 (B 0x634ea064885e3a9c49484037302724 72 (P 0x33) (P 0x583633)) (B 0x97579d8166645e554e4942372d24 72 (P 0x453f3c31) (P 0x51483f3a33)))) (B 0x5b4e978e6152433a3027 66 (P 0x519a66574c4839) (B 0x574c48 72 (P 0x5a514f4b453731) (B 0x664f 87 (K 0x3c373324) (K 0x493c37312d24)))))))
theorem ct_m37_42_102_0 : checkOneKTree (-37) (107) 42 102 0x41009201040048040000000000 0x40000000000000040000000000 0x20190c325840a4c908964224804 51 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) false t_m37_42_102_0 = true := by rfl
def t_m37_42_102_1 : CertTree := (B 0x34312e2822 87 (B 0x45423f3c39373624 66 (P 0x814e494340) (P 0x5a574e4c4940)) (B 0x37 66 (B 0x8a664939 81 (P 0x4b46453d36) (B 0x4e362a 72 (P 0x57453fa075644b46) (B 0x5846 84 (P 0x5d52514c3a3327) (P 0x887c5d4c3f3a3327)))) (P 0x5d5b584f4c4393908266555240392d)))
theorem ct_m37_42_102_1 : checkOneKTree (-37) (107) 42 102 0x41009201040048040000000000 0x40000000000000040000000000 0x20190c325840a4c908964224804 54 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) false t_m37_42_102_1 = true := by rfl
def t_m37_42_102_2 : CertTree := (P 0x4f4e4c4948464342403f3a393734312e)
theorem ct_m37_42_102_2 : checkOneKTree (-37) (107) 42 102 0x41009201040048040000000000 0x40000000000000040000000000 0x20190c325840a4c908964224804 66 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) false t_m37_42_102_2 = true := by rfl
def t_m37_42_102_3 : CertTree := (P 0x847e63615b584c4b4846433d3a3734)
theorem ct_m37_42_102_3 : checkOneKTree (-37) (107) 42 102 0x41009201040048040000000000 0x40000000000000040000000000 0x20190c325840a4c908964224804 81 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) true t_m37_42_102_3 = true := by rfl
def t_m37_42_102_4 : CertTree := (B 0x52433a373431302e28 66 (P 0x55494845403f3936) (B 0x605e5549362d 72 (P 0x6c63817c765846) (P 0x7f574c45428e51)))
theorem ct_m37_42_102_4 : checkOneKTree (-37) (107) 42 102 0x41009201040048040000000000 0x40000000000000040000000000 0x20190c325840a4c908964224804 84 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) true t_m37_42_102_4 = true := by rfl
def t_m37_42_102_5 : CertTree := (B 0x3734312e28 81 (P 0x6461554f494643403d332a) (B 0 72 (B 0x82736458463c33 66 (P 0x494542403f39) (B 0x6663605d4f4e4340 84 (P 0x30) (X 0 LeafCert.inExtraK0))) (B 0x429d64584b463c33 66 (P 0x4c392d) (B 0x635e5b4e4c4943402d 84 (P 0x3a) (K 0)))))
theorem ct_m37_42_102_5 : checkOneKTree (-37) (107) 42 102 0x41009201040048040000000000 0x40000000000000040000000000 0x20190c325840a4c908964224804 87 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) true t_m37_42_102_5 = true := by rfl
def t_m37_42_102_6 : CertTree := (B 0x3330 54 (B 0x34 81 (B 0x423c36 51 (P 0x5d5a574b453f) (B 0x3d31 84 (P 0x58514b45433a) (B 0x433a 72 (P 0x52514b45) (P 0x5d5857514f)))) (B 0 51 (B 0x3d 72 (P 0x5d5a574b45423f3c36) (B 0x4b 84 (B 0x528e666048433a 66 (P 0x46) (P 0x4e)) (P 0x6664616058524f48433f))) (B 0x4f433d3631 87 (P 0x5d55524c46423a37) (B 0x423c 84 (B 0x583f3a 66 (B 0 72 (P 0x5e514c46) (X 0x525146 LeafCert.inExtraK0)) (P 0x524c4640)) (B 0x3f3a 66 (P 0x57524c4640) (B 0x5d5745 72 (P 0x46) (P 0x46))))))) (B 0x97423c3934 81 (P 0x8885735d52463d) (B 0x4b 84 (B 0x61574843 72 (P 0x58524f453f) (B 0x66 66 (P 0x4c453f3a) (P 0x52514c4946))) (P 0x6f6d6661575248))))
theorem ct_m37_42_102_6 : checkOneKTree (-37) (107) 42 102 0x41009201040048040000000000 0x40000000000000040000000000 0x20190c325840a4c908964224804 96 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) true t_m37_42_102_6 = true := by rfl
def hp1Cert_m37_42_102 : List CertTree := [t_m37_42_102_0,t_m37_42_102_1,t_m37_42_102_2,t_m37_42_102_3,t_m37_42_102_4,t_m37_42_102_5,t_m37_42_102_6]

theorem checkHp1_m37_42_102 : checkKAll (-37) (107) 42 102 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_102 = true := by
  have hPc : (Nat.land 0x200041009201040048048000000000 (rangeMask 42 102)) = 0x41009201040048040000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) = 0x40000000000000040000000000 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (-37))))) = 0x20190c325840a4c908964224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m37_42_102
  refine checkKAll_of_dirs (cs1 := [t_m37_42_102_3,t_m37_42_102_4,t_m37_42_102_5,t_m37_42_102_6]) (aBits := [51,54,66]) (bBits := [81,84,87,96]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m37_42_102_0 ?_; refine checkKDirList_cons_tree ct_m37_42_102_1 ?_; refine checkKDirList_cons_tree ct_m37_42_102_2 ?_; rfl
  · refine checkKDirList_cons_tree ct_m37_42_102_3 ?_; refine checkKDirList_cons_tree ct_m37_42_102_4 ?_; refine checkKDirList_cons_tree ct_m37_42_102_5 ?_; refine checkKDirList_cons_tree ct_m37_42_102_6 ?_; rfl

def hp1Cert_m37_42_117 : List CertTree :=
[(B 0x342b28221f 54 (P 0x4f4c4946433d3733312e2d2a) (B 0x3d3021 96 (B 0x523c37332d2a27 84 (P 0x9c57514843) (B 0x575148 81 D (B 0x614b 87 D (P 0x4e)))) (B 0xa65237 81 (P 0x605a4697918e5148429a39) (B 0x46 84 (B 0x43 72 (P 0x605e5b554f4e4b3f) (B 0x66 87 (P 0x4b48403c33) (B 0x3c 102 (B 0x48312d24 66 (P 0x4e453f3a) (P 0x554c4536)) (B 0x31 66 (P 0x514e4c48453a2d) (K 0x605b57553a2d))))) (B 0x6497815b4e433f 66 (P 0x5548) (B 0x6648 72 (P 0x4b) (B 0x58 102 (P 0x24) (B 0x31 87 (P 0x33) (K 0))))))))),(B 0x49433d3734 66 (P 0x4f3f) (P 0x4f4c463f)),(B 0x3d3a37343130 84 (P 0x45978160575143) (P 0x4597635d4e4c48433f)),(P 0x4f4c4b4643403d3a3734),(B 0x66605e58575148433d3a37 72 D (B 0 81 (P 0x39) (K 0))),(P 0x4f4c4b4643403d3a3734),(B 0x523d3c 84 (P 0x4643) (P 0x5b584c48)),(B 0x3d3431302b2827 96 (B 0x3c332a 84 (P 0x49484643) (P 0x7061605148)) (B 0x37 81 (P 0x514b46423c39) (B 0x46 66 (B 0x64554e3a 84 (P 0x574c43) (P 0x4c48433f)) (B 0x4e3a2d 84 (P 0x5b58574c48433f) (B 0x635b4c 72 (B 0x60 87 (X 0x4b3c33 (LeafCert.neitherK0 [(17,[(-40,-1),(-27,-1)])])) (P 0x5542403c)) (B 0x7e6f60 87 (P 0x4b3c) (P 0x553c)))))))]

theorem checkHp1_m37_42_117 : checkKAll (-37) (122) 42 117 (Nat.land 0x200041009201040048048000000000 (rangeMask 42 117)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_42_117 = true := by rfl

def hp0Cert_m37_42 : List (List CertTree) := [hp1Cert_m37_42_51,hp1Cert_m37_42_54,hp1Cert_m37_42_66,hp1Cert_m37_42_72,hp1Cert_m37_42_81,hp1Cert_m37_42_84,hp1Cert_m37_42_87,hp1Cert_m37_42_96,hp1Cert_m37_42_102,hp1Cert_m37_42_117]

theorem checkHp0_m37_42 : checkHp0Cert (-37) 0x200041009201040048048000000000 42 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [51,54,66,72,81,84,87,96,102,117] hp0Cert_m37_42 = true := by
  unfold hp0Cert_m37_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_42_117 ?_
  rfl

def hp1Cert_m37_51_84 : List CertTree :=
[(B 0x43403d3a3731302b 66 (P 0x8866645a4e49484239) (P 0x827f645e5d5b574c49423f39)),(B 0x3a37 54 (P 0x5d5b55514e4c494846454340) (P 0x5d57554e4c494846424039)),(B 0x7c66615d4e4b4643 54 D (P 0x4f)),(B 0x484342403f2d2b 66 (P 0x4945) (P 0x5b5188827f645d554c))]

theorem checkHp1_m37_51_84 : checkKAll (-37) (98) 51 84 (Nat.land 0x200041009201040048048000000000 (rangeMask 51 84)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_51_84 = true := by rfl

def hp1Cert_m37_51_87 : List CertTree :=
[(B 0x5a55463c37 54 (P 0x4f4e4c4939) D),(B 0x7c6d615d4e8d645a5552463c37 54 (P 0x49) D),(B 0x4b3f39373331 54 (P 0x61605d4e4948454342) D),(B 0x4342403f3c 81 (P 0x61605d514e4b48453d) (B 0x514e8864483d 66 (P 0x70605e5549) (B 0x605849 72 (P 0x4c46) (K 0x46))))]

theorem checkHp1_m37_51_87 : checkKAll (-37) (101) 51 87 (Nat.land 0x200041009201040048048000000000 (rangeMask 51 87)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 87)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_51_87 = true := by rfl

def hp1Cert_m37_51_96 : List CertTree :=
[(B 0x3d3c3a 84 (B 0x43 87 (P 0x615a4e484542403f) (P 0x66605a4e4b4845423f)) D),(P 0x8e666461605b55524f4c4643403d3a3731302e2b),(B 0x8d524948 84 (P 0x4342) D)]

theorem checkHp1_m37_51_96 : checkKAll (-37) (110) 51 96 (Nat.land 0x200041009201040048048000000000 (rangeMask 51 96)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_51_96 = true := by rfl

def hp1Cert_m37_51_102 : List CertTree :=
[(B 0x43343331302d 96 (B 0x3c39 81 (P 0x6463605d554e4845423f) (B 0x48 66 (P 0x5d554e45423f) (B 0 87 (B 0x61554e423f37 72 D (P 0x4f403d)) (P 0x5588827b7064613f37)))) (B 0x725e58554f4c403d3a3937362e 81 (P 0x5d48) (P 0x6048))),(B 0x736440373631 72 (P 0x63605e8e8b665d524e4b) (B 0x66 81 (P 0x55514f4e3f3d3c33) (P 0x5e5d4645423d33))),(P 0x55525146423c3a36),(P 0x4e817e5e5a585146423c3a36),(B 0x8d433631 66 (B 0x81514e483f 81 (P 0x5d5b) (P 0x75605e5b)) (B 0x5755494237 81 (P 0x938172635e5d51483f) (B 0x60518e5b93815e4e48 72 D (K 0)))),(B 0x6440373631 72 (P 0x63605e5d52514e8e8b884b) (B 0x5a 81 (P 0x4f4e48463d33) (B 0x7f635d423f3d3c33 84 (K 0x5b514c43) (X 0x51493a (LeafCert.neither [21,30] [] [21,30] [[(21,1),(44,1),(57,1),(72,1),(80,1),(95,1)],[(30,1),(35,1),(66,1),(71,1),(81,1),(86,1)]] 0x804301840200100840200000 1 []))))),(B 0x483d3c3a372a28 84 (P 0x5552514c4b4342) (B 0x78726f6661605251 72 (B 0x4b 66 D (B 0 87 D (P 0x3f))) (P 0x5d4b)))]

theorem checkHp1_m37_51_102 : checkKAll (-37) (116) 51 102 (Nat.land 0x200041009201040048048000000000 (rangeMask 51 102)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_51_102 = true := by rfl

def hp1Cert_m37_51_117 : List CertTree :=
[(P 0x605e5b58554f4c494643403d3a39312e2b2a282724221f1e),(B 0x3331302d2b 84 (B 0x494097935751 81 (P 0x60453f) (B 0x64 87 (P 0x58453f) (P 0x5b4e4637))) D),(B 0x5246403d36 66 (P 0x60554e453a) (P 0x6d6155453a)),(P 0x46),(P 0x46),(B 0x5d524b4846403d36 66 (P 0x60) (P 0x60)),(B 0x3331302d2b 84 (B 0x494097935751 87 (P 0x60453f) (B 0x64 81 (P 0x37) (B 0x81608e7f5e 96 (P 0x5b55) (B 0x55 72 D (K 0))))) (B 0x49409351 87 (B 0x643f36 81 (B 0x7f5d 72 (P 0x3d) (P 0x5b3d)) (P 0x463d37)) (B 0x9764 81 (P 0x554e4c463f3d37) (B 0 72 (P 0x615b5a3f) (B 0x8e5a4e3d 96 (P 0x46452e) (K 0x5d5b45))))))]

theorem checkHp1_m37_51_117 : checkKAll (-37) (131) 51 117 (Nat.land 0x200041009201040048048000000000 (rangeMask 51 117)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (-37))))) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) hp1Cert_m37_51_117 = true := by rfl

def hp0Cert_m37_51 : List (List CertTree) := [hp1Cert_m37_51_84,hp1Cert_m37_51_87,hp1Cert_m37_51_96,hp1Cert_m37_51_102,hp1Cert_m37_51_117]

theorem checkHp0_m37_51 : checkHp0Cert (-37) 0x200041009201040048048000000000 51 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [54,66,72,81,84,87,96,102,117] hp0Cert_m37_51 = true := by
  unfold hp0Cert_m37_51
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_51_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_51_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_51_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_51_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m37_51_117 ?_
  rfl

def hp0Cert_m37_54 : List (List CertTree) :=
[[(P 0x76635e5d58554f4c49484645434240),(P 0x55514b49484645434240),(P 0x5b5a8576706661604b454342403f)],[(B 0x604945 66 (P 0x615d5a574e4c) (B 0x6664574e4c 72 D (P 0x4f)))],[(B 0x5a5249484643 66 (P 0x5d58574c) D),(B 0x61484342 66 (P 0x665e5b5a575551) D),(B 0x4543423f3c 72 (P 0x5852514c4b4946) (P 0x645e5a5752514b40)),(B 0x423c39 84 (B 0x6043 66 (P 0x5755514e453a) (P 0x5a55514e453a)) D)],[(B 0x664643403d3a3934312e2d2b28 87 (P 0x493024) (B 0 81 (P 0x4f4e3c36) (B 0x4e42362a 72 (B 0x4b 84 (P 0x645e5d584c) (K 0x514c4527)) (B 0x645d 84 (K 0x5e4c453f27) (K 0x574c453f33))))),(B 0x58514c46454342403f3d3a3934 81 (K 0x4e48) (K 0x4e48)),(B 0x5d5b554f4b4643403d3a363431302e2d2b 72 (P 0x5a4c3c33) (K 0x5a4c484533)),(P 0x5e58574c46454342403f3d3a3934),(B 0x66635e5b554f4c494643403d3a393431 72 (P 0x4e) (P 0x6051)),(B 0x43403d3a 81 (P 0x55524f484542) (B 0x48 87 (P 0x514c4942) (B 0x5542 66 (B 0x463f 72 (B 0x63524b 84 (P 0x45) (K 0)) (B 0x5d524b 84 (P 0x45) (K 0))) (B 0x5d463f 72 (B 0x524b 84 (P 0x45) (K 0)) (B 0x524b 84 (P 0x45) (K 0))))))],[(B 0x433f39 96 (P 0x4e454240) (B 0x40 84 (P 0x57514542) (P 0x7666))),(B 0x43393734 81 (P 0x5a574f4e46453f3c) (B 0x584f4e4645 84 (P 0x666057) D)),(P 0x48),(P 0x4c494645434240),(P 0x5855524843403d3937),(B 0x4c4643403d3a393734 72 (P 0x5e5b584f) (B 0x4f33 84 (B 0x57 87 (P 0x3f) (B 0x42 81 D (B 0 96 (P 0x36) (X 0 LeafCert.inExtraK0)))) (P 0x6f6360)))]]

theorem checkHp0_m37_54 : checkHp0Cert (-37) 0x200041009201040048048000000000 54 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [66,72,81,84,87,96,102,117] hp0Cert_m37_54 = true := by rfl

def hp0Cert_m37_66 : List (List CertTree) :=
[[(X 0x63615d5b5552514f4b4943 (LeafCert.neither [50] [(80,[(-51,-1),(-45,-2),(-33,2)]),(39,[(-33,1)]),(26,[(-52,-1),(-34,1)]),(21,[(-45,-1)]),(32,[(-52,1)])] [80] [[(21,1),(26,1),(32,2),(39,3),(44,-2),(50,-1),(51,-1),(57,-2),(74,1),(80,2),(81,1),(86,-1),(87,1),(92,1)]] 0 2 [(-52,-5),(-51,-4),(-45,2),(-34,4)])),(B 0x63605e5d57 72 (P 0x52) (P 0x5855))],[(B 0x5a574e433a37 81 (B 0x605d48454239 72 (P 0x72646361524640) (P 0x666463554f3d)) (B 0x605d8e51484536 72 (P 0x5e524f3d) (P 0x64615e5b58554f4640)))],[(B 0x605d4b48 84 (B 0x66635a5251 81 (P 0x584f) (P 0x584f)) D),(P 0x5d585552514e),(B 0x635a4e4845 84 (P 0x514f4c43) D)],[(B 0x664b403a3736 84 (B 0x4c877f64605a575251453f 81 (B 0 87 (P 0x4f) (P 0x49)) (B 0 87 (P 0x49) (K 0))) (B 0x8160523f 81 (P 0x5d5a584e4542) (B 0x706463615a57 87 D (K 0)))),(B 0x5a42 72 (P 0x877e646361605d55453f3c) (P 0x4f4e4b463d3c)),(B 0x5a42 72 (P 0x4c8d7e78646361605d453f3c) (P 0x4f4e4b463d3c)),(B 0x88664b4642393736 84 (P 0x58817f64605a5752) (B 0x816052 87 (P 0x5d5a584e) (B 0x63615a58 81 D (K 0))))],[(B 0x4b403f2e2d2b 87 (P 0x87785d514e45) (B 0 96 (P 0x665d55514e45) (P 0x845d887e7b6655))),(B 0x46453f 84 (B 0x5a514b483d 96 (P 0x524e) (B 0 87 (P 0x40) (P 0x584f49))) D),(B 0x5a8857514b483f 87 (P 0x70604e) (B 0 96 (P 0x4e40) (B 0 81 (P 0x815e5d5b4e49) (P 0x5d5b584e49)))),(B 0x846361605a5855514e4b453f3d 81 D D),(P 0x6f6361605a5855514e4b453f3d),(B 0x46453f 96 (P 0x605e7b5d5a514e4b) (B 0 87 (P 0x55514f4e4b40) (P 0x5e5d554f4b4940)))]]

theorem checkHp0_m37_66 : checkHp0Cert (-37) 0x200041009201040048048000000000 66 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [72,81,84,87,96,102,117] hp0Cert_m37_66 = true := by rfl

def hp0Cert_m37_72 : List (List CertTree) :=
[[(P 0x6361605b5a58575552392d)],[(B 0x6663605d5a585552514f4e4c4b49464340 81 (P 0x64) (P 0x5b))],[(P 0x78726f66646361605a524b484645403d3c39),(P 0x7875726f66646361605a524b4846453d3c39)],[(B 0x4e3c33 84 (P 0x5d5a52514f433f3d34) (B 0x635a4f888784756f6661605752483d3a 87 (P 0x40) (X 0 (LeafCert.neither [50,21] [] [50,21] [[(50,1),(57,1),(59,1),(66,1),(80,1),(87,1)],[(21,1),(30,1),(51,1),(86,1),(95,1),(116,1)]] 0x10000080c100040a0c000040200000 1 [])))),(P 0x635d4f4c8d66605a585752514b4946433f),(B 0x605d4b45423f393330 84 (B 0x5a525134 81 (B 0x4f 87 (X 0x55 LeafCert.inExtraK0) (P 0x5e55)) (P 0x584f)) (B 0x6652 81 (B 0x635a3a 87 (P 0x5b584c4946403d37) (X 0x84645e554f3d37 LeafCert.inExtraK0)) (B 0x63493a31 87 (P 0x4f4c403d37) (K 0x58554c403d37))))],[(B 0x827f58574f403d 87 (P 0x5a) (P 0x6461))]]

theorem checkHp0_m37_72 : checkHp0Cert (-37) 0x200041009201040048048000000000 72 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [81,84,87,96,102,117] hp0Cert_m37_72 = true := by rfl

def hp0Cert_m37_81 : List (List CertTree) :=
[[],[],[(B 0x6663605d5a524e4b46433f3c393633 87 (P 0x589364613d) (P 0x5b585534))],[(B 0x5a57514e463d3a3734 96 (B 0x66605d5239 87 (P 0x7e7263614c) (P 0x615e5b4f)) (B 0x66605d523c 87 (K 0x5b58554f3f36) (K 0x5b58554c4236))),(K 0x6a64615e5d5a584f4e3f3d3c3a37),(K 0x8481786463615e5d5a58524f4e4542403f3c3a37)],[(B 0x5a514e4b48453f3c 87 (P 0x6f646361605d40) (B 0x3d 96 (P 0x817e666152) (B 0x666158 102 (K 0x4c4946) (K 0x4c4946)))),(P 0x615e5d514f4e4b4945403f),(K 0x5d5a55514f4e4c4b49)]]

theorem checkHp0_m37_81 : checkHp0Cert (-37) 0x200041009201040048048000000000 81 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [84,87,96,102,117] hp0Cert_m37_81 = true := by rfl

def hp0Cert_m37_84 : List (List CertTree) :=
[[],[(P 0x66646361605e5a585755524845403f3d3c3a3937)],[(B 0x5d5a57514e48423a36 96 (X 0x847e757266646361605e52 LeafCert.inExtraK0) (K 0x5e5b5855524f45403d37)),(P 0x63615e5d5b5a58575552514f4c4946)],[(B 0x6463605a57514e4b484542403f 96 (P 0x46) (P 0x584f)),(P 0x6663605d5a585752514e4b),(K 0x7c63605e5d55524f4e4b)]]

theorem checkHp0_m37_84 : checkHp0Cert (-37) 0x200041009201040048048000000000 84 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [87,96,102,117] hp0Cert_m37_84 = true := by rfl

def hp0Cert_m37_87 : List (List CertTree) :=
[[(P 0x6461605e5d)],[(P 0x5a52514f4e4b494542)]]

theorem checkHp0_m37_87 : checkHp0Cert (-37) 0x200041009201040048048000000000 87 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [96,102,117] hp0Cert_m37_87 = true := by rfl

def hp0Cert_m37_96 : List (List CertTree) :=
[[],[(P 0x615e5d5a58514e)]]

theorem checkHp0_m37_96 : checkHp0Cert (-37) 0x200041009201040048048000000000 96 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [102,117] hp0Cert_m37_96 = true := by rfl

def hp0Cert_m37_102 : List (List CertTree) :=
[[]]

theorem checkHp0_m37_102 : checkHp0Cert (-37) 0x200041009201040048048000000000 102 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [117] hp0Cert_m37_102 = true := by rfl

def hp0Cert_m37_117 : List (List CertTree) :=
[]

theorem checkHp0_m37_117 : checkHp0Cert (-37) 0x200041009201040048048000000000 117 (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) [] hp0Cert_m37_117 = true := by rfl

def treeCert_m37 : List (List (List CertTree)) := [hp0Cert_m37_39,hp0Cert_m37_42,hp0Cert_m37_51,hp0Cert_m37_54,hp0Cert_m37_66,hp0Cert_m37_72,hp0Cert_m37_81,hp0Cert_m37_84,hp0Cert_m37_87,hp0Cert_m37_96,hp0Cert_m37_102,hp0Cert_m37_117]

theorem checkTree_m37 : checkForSCert (-37) (inExtraK0 (-37)) (inExtra (-37)) (inLoss (-37)) treeCert_m37 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-37 : Int))) = 0x200041009201040048048000000000 := by rfl
  have hA : (Nat.land 0x200041009201040048048000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x200041009201040048048000000000 = [39,42,51,54,66,72,81,84,87,96,102,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m37
  refine checkForSCertLoop_cons checkHp0_m37_39 ?_
  refine checkForSCertLoop_cons checkHp0_m37_42 ?_
  refine checkForSCertLoop_cons checkHp0_m37_51 ?_
  refine checkForSCertLoop_cons checkHp0_m37_54 ?_
  refine checkForSCertLoop_cons checkHp0_m37_66 ?_
  refine checkForSCertLoop_cons checkHp0_m37_72 ?_
  refine checkForSCertLoop_cons checkHp0_m37_81 ?_
  refine checkForSCertLoop_cons checkHp0_m37_84 ?_
  refine checkForSCertLoop_cons checkHp0_m37_87 ?_
  refine checkForSCertLoop_cons checkHp0_m37_96 ?_
  refine checkForSCertLoop_cons checkHp0_m37_102 ?_
  refine checkForSCertLoop_cons checkHp0_m37_117 ?_
  rfl

end Gk04
