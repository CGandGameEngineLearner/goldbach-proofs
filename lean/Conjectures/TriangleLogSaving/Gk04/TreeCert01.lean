import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def treeCert_m118 : List (List (List CertTree)) :=
[[]]

theorem checkTree_m118 : checkForSCert (-118) (inExtraK0 (-118)) (inExtra (-118)) (inLoss (-118)) treeCert_m118 = true := by rfl

def treeCert_m115 : List (List (List CertTree)) :=
[[[]],[]]

theorem checkTree_m115 : checkForSCert (-115) (inExtraK0 (-115)) (inExtra (-115)) (inLoss (-115)) treeCert_m115 = true := by rfl

def treeCert_m109 : List (List (List CertTree)) :=
[[]]

theorem checkTree_m109 : checkForSCert (-109) (inExtraK0 (-109)) (inExtra (-109)) (inLoss (-109)) treeCert_m109 = true := by rfl

def treeCert_m106 : List (List (List CertTree)) :=
[[[]],[]]

theorem checkTree_m106 : checkForSCert (-106) (inExtraK0 (-106)) (inExtra (-106)) (inLoss (-106)) treeCert_m106 = true := by rfl

def treeCert_m103 : List (List (List CertTree)) :=
[[[(X 0x4c4542403d3c39373634312e2d2b2a28272522211f (LeafCert.neither [26] [(87,[(-85,-1)])] [87] [[(26,1),(29,-1),(32,1),(35,1),(44,1),(51,1),(54,-1),(59,-1),(65,-1),(71,1),(72,-1),(87,2),(96,1)]] 0 1 [(-85,-1)]))]],[[]],[]]

theorem checkTree_m103 : checkForSCert (-103) (inExtraK0 (-103)) (inExtra (-103)) (inLoss (-103)) treeCert_m103 = true := by rfl

def treeCert_m100 : List (List (List CertTree)) :=
[[[],[(X 0x584c4645403f3c3a393431302e2b2a (LeafCert.neither [39] [(51,[(-66,-1)])] [51] [[(39,-1),(47,-1),(50,-1),(51,2),(54,-2),(57,-1),(59,1),(65,-2),(71,1),(72,-1),(74,-1),(77,1),(80,-1)]] 0 1 []))]],[],[]]

theorem checkTree_m100 : checkForSCert (-100) (inExtraK0 (-100)) (inExtra (-100)) (inLoss (-100)) treeCert_m100 = true := by rfl

def treeCert_m99 : List (List (List CertTree)) :=
[[[(P 0x39382a2321)]],[[]],[]]

theorem checkTree_m99 : checkForSCert (-99) (inExtraK0 (-99)) (inExtra (-99)) (inLoss (-99)) treeCert_m99 = true := by rfl

def treeCert_m97 : List (List (List CertTree)) :=
[[[]],[]]

theorem checkTree_m97 : checkForSCert (-97) (inExtraK0 (-97)) (inExtra (-97)) (inLoss (-97)) treeCert_m97 = true := by rfl

def treeCert_m94 : List (List (List CertTree)) :=
[[[],[(P 0x605b58524f49484643403f3d3a373631302e)],[(P 0x48453c3a39),(P 0x46454342403d3a39373431302e2d2b2a151210)]],[[],[(X 0x61605d494846453d3a393631302e282725 (LeafCert.neither [39] [(66,[(-61,-1)])] [66] [[(39,-1),(44,1),(50,1),(51,1),(59,1),(65,1),(66,2),(71,-1),(80,1),(81,1),(86,-1)]] 0 1 []))]],[[]],[]]

theorem checkTree_m94 : checkForSCert (-94) (inExtraK0 (-94)) (inExtra (-94)) (inLoss (-94)) treeCert_m94 = true := by rfl

def hp0Cert_m91_96 : List (List CertTree) :=
[[],[(X 0x465a544b4845403c3a39363431 (LeafCert.neither [44] [(50,[(-55,1)])] [50] [[(44,1),(47,-1),(50,2),(51,1),(54,-1),(57,2),(59,1),(66,1)]] 0 1 [(-55,2)]))],[(B 0x48342d 105 (X 0x40302b LeafCert.inExtraK0) (X 0x61604643423f3c3a3331302e2b (LeafCert.neither [30] [(57,[(-60,1)])] [57] [[(30,-1),(35,-1),(47,1),(50,1),(51,-1),(54,1),(57,2),(65,1),(74,1),(77,-1),(80,-1),(81,1),(86,1),(87,-1),(92,-1)]] 0 1 [(-60,1)])))],[(B 0x483330 105 (X 0x5a403631 LeafCert.inExtraK0) (P 0x634b464543423f3d3c3631)),(K 0x4b48464543423f3d3a36343331302e2d),(B 0x302d2724 102 (B 0x343125 105 (X 0x605b54524b48403f (LeafCert.neither [44] [(50,[(-70,1)])] [50] [[(44,1),(47,-1),(50,2),(51,1),(54,-1),(57,2),(59,1),(65,1),(66,1),(72,1),(74,1),(81,1)]] 0 1 [(-70,2)])) (P 0x554945435a4b463f36)) (B 0x33 105 (X 0x403d6f45423f36312e2b (LeafCert.neither [54] [(51,[(-69,-2),(-66,-1),(-61,2),(-54,4)]),(44,[(-69,1),(-54,-1)]),(57,[(-61,1)]),(30,[(-69,-1)])] [54] [[(30,1),(39,1),(51,1),(54,1),(71,1),(80,1),(92,1),(95,1)]] 0x900100800048008040000000 1 [])) (X 0x49423f3d3c36312e2b28 (LeafCert.neither [54,71] [(51,[(-69,-1),(-66,2),(-63,-1)]),(30,[(-66,-1)]),(44,[(-69,-1)])] [54,71] [[(44,-1),(47,1),(50,-1),(51,-1),(54,1),(57,-1),(65,-1),(72,-1),(74,-1),(81,-1)],[(30,1),(44,1),(47,-1),(50,1),(51,2),(57,1),(65,1),(71,1),(72,1),(74,1),(81,1),(92,1),(95,1)]] 0x900000800048000040000000 1 []))))]]

theorem checkHp0_m91_96 : checkHp0Cert (-91) 0x1200241000000000000000000000000 96 (inExtraK0 (-91)) (inExtra (-91)) (inLoss (-91)) [102,105,117,120] hp0Cert_m91_96 = true := by rfl

def hp0Cert_m91_102 : List (List CertTree) :=
[[],[(X 0x495a43403f3c3734302e2d2b28 (LeafCert.neither [47,57] [(81,[(-63,1),(-55,-1),(-52,1)]),(66,[(-70,-1),(-67,1),(-55,-1)]),(50,[(-70,-1),(-67,1)]),(32,[(-67,1)]),(51,[(-63,-1)])] [66,81] [[(32,-1),(35,-1),(44,1),(47,1),(50,1),(51,1),(54,-1),(57,-2),(59,-1),(65,1),(66,2),(72,1),(74,-2),(77,1),(96,-1)],[(32,1),(35,1),(44,-1),(47,1),(50,1),(51,-1),(54,-1),(59,-1),(65,-1),(72,-1),(77,-1),(81,2),(96,1)]] 0 1 [(-70,-1),(-67,1),(-63,-2),(-55,-1),(-52,1)]))],[(K 0x5d5b55544b4645403f3d3634331c1b),(X 0x43376f645b554e4b48453f3d36302e2d2b272524211f1b (LeafCert.neither [44,54] [(21,[(-63,1)])] [44,54] [[(21,-1),(39,-1),(44,1),(47,-1),(51,1),(65,-1),(66,-1),(72,-1),(74,-1),(81,-1),(87,1),(95,1),(107,-1),(110,-1)],[(21,-1),(39,-1),(51,1),(54,1),(77,1),(95,1),(107,-1),(110,-1)]] 0 1 [(-63,2)]))]]

theorem checkHp0_m91_102 : checkHp0Cert (-91) 0x1200241000000000000000000000000 102 (inExtraK0 (-91)) (inExtra (-91)) (inLoss (-91)) [105,117,120] hp0Cert_m91_102 = true := by rfl

def hp0Cert_m91_105 : List (List CertTree) :=
[[(X 0x4b464542403f3d3c3736343331302d (LeafCert.neither [54,39] [(47,[(-63,-1)])] [54,39] [[(47,1),(50,-1),(54,1),(59,1),(66,1),(72,1),(77,1),(80,1),(81,-1),(87,1)],[(39,1),(47,-1),(50,1),(51,1),(59,-1),(66,-1),(72,-1),(77,-1),(81,1),(87,-1),(92,1),(95,1)]] 0x900100000048008000000000 1 []))]]

theorem checkHp0_m91_105 : checkHp0Cert (-91) 0x1200241000000000000000000000000 105 (inExtraK0 (-91)) (inExtra (-91)) (inLoss (-91)) [117,120] hp0Cert_m91_105 = true := by rfl

def hp0Cert_m91_117 : List (List CertTree) :=
[[]]

theorem checkHp0_m91_117 : checkHp0Cert (-91) 0x1200241000000000000000000000000 117 (inExtraK0 (-91)) (inExtra (-91)) (inLoss (-91)) [120] hp0Cert_m91_117 = true := by rfl

def hp0Cert_m91_120 : List (List CertTree) :=
[]

theorem checkHp0_m91_120 : checkHp0Cert (-91) 0x1200241000000000000000000000000 120 (inExtraK0 (-91)) (inExtra (-91)) (inLoss (-91)) [] hp0Cert_m91_120 = true := by rfl

def treeCert_m91 : List (List (List CertTree)) := [hp0Cert_m91_96,hp0Cert_m91_102,hp0Cert_m91_105,hp0Cert_m91_117,hp0Cert_m91_120]

theorem checkTree_m91 : checkForSCert (-91) (inExtraK0 (-91)) (inExtra (-91)) (inLoss (-91)) treeCert_m91 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-91 : Int))) = 0x1200241000000000000000000000000 := by rfl
  have hA : (Nat.land 0x1200241000000000000000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200241000000000000000000000000 = [96,102,105,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m91
  refine checkForSCertLoop_cons checkHp0_m91_96 ?_
  refine checkForSCertLoop_cons checkHp0_m91_102 ?_
  refine checkForSCertLoop_cons checkHp0_m91_105 ?_
  refine checkForSCertLoop_cons checkHp0_m91_117 ?_
  refine checkForSCertLoop_cons checkHp0_m91_120 ?_
  rfl

def treeCert_m90 : List (List (List CertTree)) :=
[[[(B 0x645b4b4a453c36302e2d27252421 107 (P 0x2b2a28) (P 0x423a39312a28)),(P 0x49474241403c3a3937353431302e2d2b2a),(P 0x3b3a39382c2b2a1a),(B 0x4a3f38353029252423221c1b1712100f0d0c 95 D (P 0x36312e2d))]],[[(P 0x35),(B 0x4a47423e3c3b383736343331302d2c282724 107 (P 0x2a) (K 0x2e)),(P 0x45443c3b38373635343330)]],[[(P 0x3b3a3938),(P 0x48443f3b3a393835)]],[[(P 0x45443f3635)]],[[]],[]]

theorem checkTree_m90 : checkForSCert (-90) (inExtraK0 (-90)) (inExtra (-90)) (inLoss (-90)) treeCert_m90 = true := by rfl

def treeCert_m88 : List (List (List CertTree)) :=
[[[],[],[(B 0x37342e2d2b28 105 (P 0x4b49464542403f3c392a) (P 0x4948464342403f3c3930)),(P 0x4b494542403f)],[(B 0x363127241e1b 105 (X 0x5d403433302d2b28251f (LeafCert.neither [71] [(72,[(-58,-1),(-52,2),(-49,-2)]),(66,[(-52,1),(-49,-2)]),(65,[(-55,1),(-49,-2)]),(59,[(-61,1),(-49,-1)]),(57,[(-66,1),(-63,1),(-54,3),(-51,-1)]),(54,[(-66,1),(-54,1)]),(21,[(-66,-1),(-63,1)]),(44,[(-61,1)]),(51,[(-66,-1)])] [72] [[(44,1),(47,1),(50,1),(51,1),(54,1),(59,1),(65,2),(66,2),(71,1),(72,2),(74,-1),(80,1),(87,1)]] 0 1 [(-66,5),(-63,1),(-61,1),(-58,-11),(-55,9),(-54,12),(-52,3),(-51,-4)])) (P 0x58554c4b49484643403f3d3c34332b28251f1c)),(B 0x39 102 (P 0x574b49484645403c36343130) (X 0x66636058524c4b46403d3330 (LeafCert.neither [65,44] [(51,[(-61,1)])] [65,44] [[(51,1),(57,1),(59,1),(65,1),(72,1),(80,1)],[(44,1),(50,1),(51,-1),(57,-1),(59,-1),(66,1),(80,-1),(87,1)]] 0x101020a08000000000000 1 [(-61,3)]))),(B 0x36302d2724221e1b 105 (X 0x5748454039341c LeafCert.inExtraK0) (P 0x4b3a635d4948464542403f3c34332e2b25))]],[[],[(P 0x4b494846454342403f3c3937361f1e)],[(P 0x4b4946454342403f3d3c3736342e2d),(K 0x5d4c4b4948464342403f3c36343331302d)]],[[(K 0x4c4b49454342403d3c39)]],[[]],[]]

theorem checkTree_m88 : checkForSCert (-88) (inExtraK0 (-88)) (inExtra (-88)) (inLoss (-88)) treeCert_m88 = true := by rfl

def hp0Cert_m85_87 : List (List CertTree) :=
[[(K 0x584e4c64554b4943403d3c3a3736333130)],[(P 0x43423c3a),(B 0x463f36 96 (P 0x5b584b4948403d3a3937) (K 0x514e494843403d3a39))],[(P 0x4b4845423f3c3936),(P 0x42403f3d39)],[(B 0x2a28251f1c1610 99 (B 0x4e4b4845423f3c3933302d2b271e 102 (P 0x4c432e) (X 0x3d2e LeafCert.inExtraK0)) (B 0x34302b271e1b12 102 (P 0x464543403d3c3a3933312e2d) (K 0x4b4543403d3a393733312e2d21))),(B 0x4b37362b2827251f1e1c16 102 (P 0x31302e2d15) (X 0x4c4645403f3a39302e2d21 (LeafCert.neither [26] [(51,[(-69,1)]),(50,[(-103,-1),(-94,-1),(-70,1),(-61,1)]),(5,[(-103,-1),(-70,1)]),(17,[(-94,-1)]),(29,[(-103,-1)])] [51] [[(5,-1),(17,-2),(26,-1),(29,-1),(30,-1),(47,1),(50,1),(51,2),(54,1),(59,-1),(71,1),(72,-1),(80,1),(92,-1),(96,-2),(105,-1),(117,-1)]] 0 1 [(-103,-2),(-94,-1),(-70,1),(-69,1),(-61,-2)]))),(P 0x3f3d3c3a3937343331302e2d2b),(P 0x6345423c39211f)]]

theorem checkHp0_m85_87 : checkHp0Cert (-85) 0x1200049008000000000000000000000 87 (inExtraK0 (-85)) (inExtra (-85)) (inLoss (-85)) [96,99,102,117,120] hp0Cert_m85_87 = true := by rfl

def hp0Cert_m85_96 : List (List CertTree) :=
[[],[],[(B 0x3f3c37 102 (P 0x464543424039) (P 0x4b4945434240)),(P 0x46454342403f)],[(B 0x3c2b251e1b 102 (P 0x45423a6a67664e4c4946403f3934312e28211f) (P 0x665b4e4c4b4948464543403f3d36342e2d28211f1c)),(B 0x3c392e2825 99 (P 0x4b4846454036343130) (K 0x4b3a70695a4e494846403f3d373330)),(B 0x342e753c36312b25221e1b 102 (X 0x46403f39 (LeafCert.neitherK0 [(87,[(-76,-1),(-70,-1),(-66,1),(-63,1),(-60,-1),(-55,-1),(-54,3),(-52,2),(-49,2),(-48,-2)]),(77,[(-76,3),(-70,2),(-66,-1),(-55,2),(-54,-4),(-52,-5),(-49,-4),(-48,1)]),(71,[(-76,-1),(-70,-1),(-55,-1),(-54,1),(-52,2),(-49,2)]),(65,[(-76,-1),(-52,1)]),(57,[(-76,2),(-70,-2),(-66,-1),(-63,1),(-55,-2),(-49,4)]),(54,[(-76,-1),(-70,1),(-66,1),(-55,1),(-49,-2)]),(47,[(-66,-1),(-49,1)]),(26,[(-70,1)]),(44,[(-76,-1)]),(51,[(-66,1)])])) (P 0x5b4e4c4b494845433f3d3321))]]

theorem checkHp0_m85_96 : checkHp0Cert (-85) 0x1200049008000000000000000000000 96 (inExtraK0 (-85)) (inExtra (-85)) (inLoss (-85)) [99,102,117,120] hp0Cert_m85_96 = true := by rfl

def hp0Cert_m85_99 : List (List CertTree) :=
[[],[(K 0x605e58574e49484342403937362d2b2a2827221f1e)],[(P 0x4946454342403f3d3c39373634312e2d2b2827),(P 0x4b4948454342403f3c3736343331302d)]]

theorem checkHp0_m85_99 : checkHp0Cert (-85) 0x1200049008000000000000000000000 99 (inExtraK0 (-85)) (inExtra (-85)) (inLoss (-85)) [102,117,120] hp0Cert_m85_99 = true := by rfl

def hp0Cert_m85_102 : List (List CertTree) :=
[[],[(P 0x4c4948464542403d3c39)]]

theorem checkHp0_m85_102 : checkHp0Cert (-85) 0x1200049008000000000000000000000 102 (inExtraK0 (-85)) (inExtra (-85)) (inLoss (-85)) [117,120] hp0Cert_m85_102 = true := by rfl

def hp0Cert_m85_117 : List (List CertTree) :=
[[]]

theorem checkHp0_m85_117 : checkHp0Cert (-85) 0x1200049008000000000000000000000 117 (inExtraK0 (-85)) (inExtra (-85)) (inLoss (-85)) [120] hp0Cert_m85_117 = true := by rfl

def hp0Cert_m85_120 : List (List CertTree) :=
[]

theorem checkHp0_m85_120 : checkHp0Cert (-85) 0x1200049008000000000000000000000 120 (inExtraK0 (-85)) (inExtra (-85)) (inLoss (-85)) [] hp0Cert_m85_120 = true := by rfl

def treeCert_m85 : List (List (List CertTree)) := [hp0Cert_m85_87,hp0Cert_m85_96,hp0Cert_m85_99,hp0Cert_m85_102,hp0Cert_m85_117,hp0Cert_m85_120]

theorem checkTree_m85 : checkForSCert (-85) (inExtraK0 (-85)) (inExtra (-85)) (inLoss (-85)) treeCert_m85 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-85 : Int))) = 0x1200049008000000000000000000000 := by rfl
  have hA : (Nat.land 0x1200049008000000000000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200049008000000000000000000000 = [87,96,99,102,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m85
  refine checkForSCertLoop_cons checkHp0_m85_87 ?_
  refine checkForSCertLoop_cons checkHp0_m85_96 ?_
  refine checkForSCertLoop_cons checkHp0_m85_99 ?_
  refine checkForSCertLoop_cons checkHp0_m85_102 ?_
  refine checkForSCertLoop_cons checkHp0_m85_117 ?_
  refine checkForSCertLoop_cons checkHp0_m85_120 ?_
  rfl

def treeCert_m82 : List (List (List CertTree)) :=
[[[],[(K 0x4e4c4b49454342403f3d3a3937363433)],[(X 0x5b58574f4e4b423f3d3c3a393736333130 (LeafCert.neither [21] [(30,[(-69,1)])] [30] [[(21,1),(30,2),(39,-1),(47,-1),(50,-1),(54,-1),(59,1),(71,1),(74,1),(77,-1),(80,1)]] 0 1 [(-69,1)])),(P 0x4c4b494642403f3d3c3a373634333130)],[(B 0x3c34312e2d2b25221f1c1b19 99 (B 0x4342363330 96 (X 0x463f3a37 LeafCert.inExtraK0) (X 0x49483f37 LeafCert.inExtraK0)) (B 0x4e49434239302421 96 D (P 0x483d3a37))),(B 0x4e4b46403f39373431 99 (P 0x3d3a36) (X 0x3a33 (LeafCert.neither [32,39] [] [32,39] [[(32,1),(44,1),(54,1),(65,1),(66,1),(87,1)],[(39,1),(47,1),(51,1),(59,1),(72,1),(80,1)]] 0x8101060848908100000000 1 []))),(K 0x7c6d665e4f49483f3d3937363431302e2b2a2522)]],[[(K 0x4e4c4b4946454342403f3c39)],[(B 0x69604e46453f3c363331302d2a2824221f 99 (P 0x42342e) D),(P 0x403f3d3c3a373634333130)]],[[],[(P 0x6a6663584f4e4c4b49464342403f3937312e2b2824221f1e)]],[[]],[]]

theorem checkTree_m82 : checkForSCert (-82) (inExtraK0 (-82)) (inExtra (-82)) (inLoss (-82)) treeCert_m82 = true := by rfl

def hp0Cert_m81_86 : List (List CertTree) :=
[[(P 0x615e5453504b4a484744423c3b),(P 0x4d4c4846454443423f3c3a3837)],[(B 0x47444120 92 (P 0x4b43423c37) (B 0x4f4342403c37 95 (X 0x3a LeafCert.inExtraK0) (X 0x3a LeafCert.inExtraK0)))],[(B 0x504b43413c3a 102 (P 0x453f3e36) D),(P 0x4b47454443413e3c3a),(B 0x4832 102 (B 0x47443e36 92 (P 0x4b423c34) (B 0x4f4342403c34 95 (X 0x37 LeafCert.inExtraK0) (X 0x37 LeafCert.inExtraK0))) D)],[(B 0x3c3b38312c27 102 (P 0x45433f3e2f2d) D),(B 0x403b38312c2723221a1913 92 (P 0x46433e) (P 0x49433e1c16)),(P 0x2f2e201f17),(B 0x403c3b3836312d2c2a2723221e1a1913 92 (P 0x49433e) (P 0x46433e1c16)),(B 0x433e3c3b382b27 102 (P 0x453f) D)],[(B 0x4825 110 (P 0x413e3c3734) (B 0 107 (P 0x4b49474441342b) (B 0x4f3331 102 (P 0x4443423e2e) (P 0x61504e4b4342342e)))),(B 0x4834312d 107 (P 0x474241403c3a2b) (B 0x675f58504f403c33 102 (P 0x2e) (P 0x30))),(P 0x3f3e3d3c3a3736343331302f),(P 0x454442413c),(P 0x4544413e3c),(B 0x483b383123 102 (P 0x413e34322e) (P 0x4e4d47443e342e))]]

theorem checkHp0_m81_86 : checkHp0Cert (-81) 0x1104840904000000000000000000000 86 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [92,95,102,107,110,116,120] hp0Cert_m81_86 = true := by rfl

def hp0Cert_m81_92 : List (List CertTree) :=
[[(P 0x4f4e4c4b47464544434241403f3e3c3736343331)],[(B 0x4c4967615c504f4b4643413c3735341c1b16 102 (P 0x3833) D),(P 0x4b47444338373534)],[(B 0x6458504f4d4b4643403e3c1f1c1b1913 102 (P 0x3f) D),(P 0x4b4644432f2e),(P 0x554f4d4b4643403e3c22201c1b1913)],[(B 0x4b3c3b363027221b1a 102 (P 0x413e3820) D),(P 0x4743424140),(P 0x5b4c473d6d63504f4b43403c3b3a3731),(B 0x4b3c3b 102 (P 0x413e) D)],[(B 0x48362e2724211c1b 116 (P 0x3b3831221f) (B 0x45331f 107 (B 0x504f4b47433d34 110 (B 0x4c3a 102 (P 0x37) (X 0 LeafCert.inExtraK0)) (P 0x493a)) (B 0x6d504d4c4b433d3c 102 (P 0x42413e) (B 0x30 110 (X 0x37 LeafCert.inExtraK0) (K 0x3f372d))))),(P 0x454443413f3e3d3634302f2e23211f1b),(B 0x4b5a4f48434240 102 (P 0x4c44) (X 0x44 (LeafCert.inLossNotExtra [44] [(59,[(-61,1)])] [59] [[(44,1),(59,2),(72,1),(74,1),(87,1)]]))),(B 0x564e746a65645e504d4c4a4845413f3e3635302524211f1b 107 D (K 0)),(P 0x4e4d5a48433e3c3b3a382321)]]

theorem checkHp0_m81_92 : checkHp0Cert (-81) 0x1104840904000000000000000000000 92 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [95,102,107,110,116,120] hp0Cert_m81_92 = true := by rfl

def hp0Cert_m81_95 : List (List CertTree) :=
[[],[(P 0x4e4b494746454442414038373231201f)],[(X 0x4645444241403f33 (LeafCert.neither [50,44] [(59,[(-44,-1)])] [50,44] [[(50,1),(57,1),(59,1),(65,1),(66,1),(74,1)],[(44,1),(51,1),(59,1),(65,1),(72,1),(80,1)]] 0x101020808100000000000 1 [(-44,3)])),(B 0x6a63504f4b4335313022201e1c16 102 (P 0x454442414032) D)],[(B 0x4e45443f3e3b 107 (P 0x433d3a) (X 0x403a (LeafCert.inLossNotExtra [50,44] [(65,[(-44,-1)])] [50,65] [[(50,1),(57,1),(59,1),(66,1),(71,1),(80,1)],[(44,1),(51,1),(65,2),(72,1),(86,1)]]))),(B 0x3b3634302c29271a 102 (B 0x45443f3817 107 (P 0x4b4946433a) (X 0x47463d3a (LeafCert.neither [44,65] [(59,[(-66,1),(-45,-1)]),(50,[(-66,1)])] [44,65] [[(44,1),(50,-2),(51,1),(57,-2),(59,-1),(66,-2),(71,-2),(72,1),(74,-2),(80,-1),(86,1)],[(50,1),(57,1),(59,1),(65,1),(66,1),(71,1),(74,1),(80,1)]] 0x104860a04000000000000 1 [(-66,3)]))) D)],[(P 0x4d4342403e201b),(P 0x4b46444342403f3d2c2b2a2724211f),(B 0x4c44434241403f35343331302d2b29272421 107 (X 0x3c LeafCert.inExtraK0) (X 0x3c LeafCert.inExtraK0)),(P 0x38361a)]]

theorem checkHp0_m81_95 : checkHp0Cert (-81) 0x1104840904000000000000000000000 95 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [102,107,110,116,120] hp0Cert_m81_95 = true := by rfl

def hp0Cert_m81_102 : List (List CertTree) :=
[[],[(P 0x504f4e4d4b4947433c1e)],[(P 0x4c4241),(X 0x4f4e4c474441403f (LeafCert.neither [51,65] [(57,[(-59,1)])] [51,65] [[(51,1),(57,-1),(59,1),(66,-1),(71,-1),(72,1),(74,-1),(86,1)],[(57,1),(65,1),(66,1),(71,1),(74,1),(80,1)]] 0x104860200000000000000 1 [(-59,3)]))],[(B 0x4b474443423e3d 110 (P 0x3f) (P 0x4641))]]

theorem checkHp0_m81_102 : checkHp0Cert (-81) 0x1104840904000000000000000000000 102 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [107,110,116,120] hp0Cert_m81_102 = true := by rfl

def hp0Cert_m81_107 : List (List CertTree) :=
[[(P 0x475b584e4b4a48454342413f3c3a),(P 0x4b494847444342403d3b3a38)]]

theorem checkHp0_m81_107 : checkHp0Cert (-81) 0x1104840904000000000000000000000 107 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [110,116,120] hp0Cert_m81_107 = true := by rfl

def hp0Cert_m81_110 : List (List CertTree) :=
[[]]

theorem checkHp0_m81_110 : checkHp0Cert (-81) 0x1104840904000000000000000000000 110 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [116,120] hp0Cert_m81_110 = true := by rfl

def hp0Cert_m81_116 : List (List CertTree) :=
[[]]

theorem checkHp0_m81_116 : checkHp0Cert (-81) 0x1104840904000000000000000000000 116 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [120] hp0Cert_m81_116 = true := by rfl

def hp0Cert_m81_120 : List (List CertTree) :=
[]

theorem checkHp0_m81_120 : checkHp0Cert (-81) 0x1104840904000000000000000000000 120 (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) [] hp0Cert_m81_120 = true := by rfl

def treeCert_m81 : List (List (List CertTree)) := [hp0Cert_m81_86,hp0Cert_m81_92,hp0Cert_m81_95,hp0Cert_m81_102,hp0Cert_m81_107,hp0Cert_m81_110,hp0Cert_m81_116,hp0Cert_m81_120]

theorem checkTree_m81 : checkForSCert (-81) (inExtraK0 (-81)) (inExtra (-81)) (inLoss (-81)) treeCert_m81 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-81 : Int))) = 0x1104840904000000000000000000000 := by rfl
  have hA : (Nat.land 0x1104840904000000000000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1104840904000000000000000000000 = [86,92,95,102,107,110,116,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m81
  refine checkForSCertLoop_cons checkHp0_m81_86 ?_
  refine checkForSCertLoop_cons checkHp0_m81_92 ?_
  refine checkForSCertLoop_cons checkHp0_m81_95 ?_
  refine checkForSCertLoop_cons checkHp0_m81_102 ?_
  refine checkForSCertLoop_cons checkHp0_m81_107 ?_
  refine checkForSCertLoop_cons checkHp0_m81_110 ?_
  refine checkForSCertLoop_cons checkHp0_m81_116 ?_
  refine checkForSCertLoop_cons checkHp0_m81_120 ?_
  rfl

def treeCert_m79 : List (List (List CertTree)) :=
[[[],[(K 0x54514c4b494342403f3d3c3a3937363433302e2b)],[(B 0x463f3a363431302e2d2b2825211f 96 (P 0x3d3c393733) (P 0x4948454342403c39373324))]],[[],[(P 0x48463a39)]],[],[]]

theorem checkTree_m79 : checkForSCert (-79) (inExtraK0 (-79)) (inExtra (-79)) (inLoss (-79)) treeCert_m79 = true := by rfl

def hp0Cert_m78_80 : List (List CertTree) :=
[[(X 0x4f4c4948423f3d3b (LeafCert.inLossNotExtra [35] [(47,[(-52,1)])] [47] [[(35,1),(47,2),(54,1),(59,1),(66,1)]])),(P 0x413231302e2a28252421)],[(B 0x474442413a2f2e2c2a2725 95 (B 0x48 92 (X 0x403d LeafCert.inExtraK0) (X 0x403d LeafCert.inExtraK0)) (P 0x504948))],[(B 0x4d42413e23 95 (P 0x483d) (B 0x3d 92 (X 0x40 (LeafCert.inLossNotExtra [35] [(47,[(-63,1)])] [47] [[(35,1),(47,2),(54,1),(59,1),(65,1),(66,1),(77,1)]])) (K 0x403a))),(B 0x3e35332a29252420 99 (B 0x4d424139373427 95 (B 0x48 92 (X 0x403d LeafCert.inExtraK0) (X 0x403a LeafCert.inExtraK0)) (P 0x504948)) D)],[(P 0x4e403f3d393431),(B 0x6a5850423f3d3934282722 99 (X 0x37 LeafCert.inExtraK0) D),(X 0x4c453f3d3a39383736343331302e2a2725 LeafCert.inExtraK0),(B 0x654e4744403934312d2a27221f 99 (B 0x454237 92 (P 0x30) (B 0 95 (X 0x33 LeafCert.inExtraK0) (X 0x33 LeafCert.inExtraK0))) D),(P 0x51444140201f1b)]]

theorem checkHp0_m78_80 : checkHp0Cert (-78) 0x204808900100000000000000000000 80 (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) [92,95,99,107,110,117] hp0Cert_m78_80 = true := by rfl

def hp0Cert_m78_92 : List (List CertTree) :=
[[(K 0x504f4e4d494846454342413f3d3a38373634)],[(B 0x644746433f1f1e1c1916 99 (X 0x4945444241 LeafCert.inExtraK0) D),(P 0x50494847464542)],[(B 0x67504f4443403f1f1e1c16 99 (P 0x42413e) D),(B 0x4e4d4645423f 95 (X 0x44 LeafCert.inExtraK0) (K 0x44)),(B 0x504f4e403f1f1e1c16 99 (P 0x47464544423e) D)],[(B 0x484340393634312a2724221f1e 99 (B 0x4d45 110 (B 0x51504e4237 107 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)) (P 0x4e4c46423e)) D),(P 0x48423e),(B 0x654e4467645f5d504b4a332d 99 (X 0x41 LeafCert.inExtraK0) D)]]

theorem checkHp0_m78_92 : checkHp0Cert (-78) 0x204808900100000000000000000000 92 (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) [95,99,107,110,117] hp0Cert_m78_92 = true := by rfl

def hp0Cert_m78_95 : List (List CertTree) :=
[[],[(X 0x4d49484745444342 LeafCert.inExtraK0)],[(K 0x5c4d4c494645444342403e3d3a39373433),(B 0x5047464342401c 99 (X 0x4945443e LeafCert.inExtraK0) D)],[(B 0x504845434039 110 (P 0x3a) (B 0x423e 107 (X 0x47413f LeafCert.inExtraK0) (X 0x413f3d LeafCert.inExtraK0)))]]

theorem checkHp0_m78_95 : checkHp0Cert (-78) 0x204808900100000000000000000000 95 (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) [99,107,110,117] hp0Cert_m78_95 = true := by rfl

def hp0Cert_m78_99 : List (List CertTree) :=
[[],[(P 0x5851504f4e4d49473f3e1f)],[(X 0x4e4b4746454441 LeafCert.inExtraK0),(P 0x484642)]]

theorem checkHp0_m78_99 : checkHp0Cert (-78) 0x204808900100000000000000000000 99 (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) [107,110,117] hp0Cert_m78_99 = true := by rfl

def hp0Cert_m78_107 : List (List CertTree) :=
[]

theorem checkHp0_m78_107 : checkHp0Cert (-78) 0x204808900100000000000000000000 107 (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) [110,117] hp0Cert_m78_107 = true := by rfl

def hp0Cert_m78_110 : List (List CertTree) :=
[]

theorem checkHp0_m78_110 : checkHp0Cert (-78) 0x204808900100000000000000000000 110 (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) [117] hp0Cert_m78_110 = true := by rfl

def hp0Cert_m78_117 : List (List CertTree) :=
[]

theorem checkHp0_m78_117 : checkHp0Cert (-78) 0x204808900100000000000000000000 117 (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) [] hp0Cert_m78_117 = true := by rfl

def treeCert_m78 : List (List (List CertTree)) := [hp0Cert_m78_80,hp0Cert_m78_92,hp0Cert_m78_95,hp0Cert_m78_99,hp0Cert_m78_107,hp0Cert_m78_110,hp0Cert_m78_117]

theorem checkTree_m78 : checkForSCert (-78) (inExtraK0 (-78)) (inExtra (-78)) (inLoss (-78)) treeCert_m78 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-78 : Int))) = 0x204808900100000000000000000000 := by rfl
  have hA : (Nat.land 0x204808900100000000000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x204808900100000000000000000000 = [80,92,95,99,107,110,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m78
  refine checkForSCertLoop_cons checkHp0_m78_80 ?_
  refine checkForSCertLoop_cons checkHp0_m78_92 ?_
  refine checkForSCertLoop_cons checkHp0_m78_95 ?_
  refine checkForSCertLoop_cons checkHp0_m78_99 ?_
  refine checkForSCertLoop_cons checkHp0_m78_107 ?_
  refine checkForSCertLoop_cons checkHp0_m78_110 ?_
  refine checkForSCertLoop_cons checkHp0_m78_117 ?_
  rfl

def treeCert_m76 : List (List (List CertTree)) :=
[[[(X 0x614f4c4b49484642403f3d3c3a3634333130 LeafCert.inExtraK0)],[(B 0x4c453c7360483f3936312e28272522 87 (P 0x4e4943403d3a34) (P 0x4b4943423d3734))],[(B 0x48312e2825 105 (P 0x4543423d3c37363330) (P 0x43724b453c7370644f3f)),(P 0x4f4e4c4b4946423d3c3a37363331),(P 0x55524f484542403c363330)]],[[],[(X 0x6f645d55524e4c453f3d3c36343331302e (LeafCert.neither [44,54] [(39,[(-51,-1)])] [44,54] [[(39,-1),(44,1),(47,-1),(51,-1),(57,-1),(65,-1),(66,-1),(72,1),(74,-1),(77,-1)],[(39,1),(54,1),(57,1),(59,1),(74,1),(77,1)]] 0x24000a40008000000000 1 []))],[(K 0x6f60514943736c645b524c453f3d3c36302e2524211f),(X 0x4946736c635b52514c453d3c3634302e (LeafCert.neither [21,57] [(39,[(-81,1)])] [21,57] [[(21,1),(39,1),(54,1),(77,1),(95,1),(110,1)],[(39,1),(57,1),(59,1),(72,1),(77,1),(92,1)]] 0x4000800020000040008000200000 1 [(-81,-4)]))]],[[],[(K 0x5d52514e4c4b4845423f3d3c3a)]],[[]],[]]

theorem checkTree_m76 : checkForSCert (-76) (inExtraK0 (-76)) (inExtra (-76)) (inLoss (-76)) treeCert_m76 = true := by rfl

def hp1Cert_m73_84_87 : List CertTree :=
[]

theorem checkHp1_m73_84_87 : checkKAll (-73) (98) 84 87 (Nat.land 0x1200248009000000000000000000000 (rangeMask 84 87)) (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 87)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 87)) (-73))))) (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) hp1Cert_m73_84_87 = true := by rfl

def hp1Cert_m73_84_99 : List CertTree :=
[(K 0x4e4c4b494846454342403f3c3a3937)]

theorem checkHp1_m73_84_99 : checkKAll (-73) (110) 84 99 (Nat.land 0x1200248009000000000000000000000 (rangeMask 84 99)) (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 99)) (-73))))) (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) hp1Cert_m73_84_99 = true := by rfl

def hp1Cert_m73_84_102 : List CertTree :=
[(P 0x514c4b49484643403f3d3c3a37),(P 0x4f4e4c4b48464543423f3937)]

theorem checkHp1_m73_84_102 : checkKAll (-73) (113) 84 102 (Nat.land 0x1200248009000000000000000000000 (rangeMask 84 102)) (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 102)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 102)) (-73))))) (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) hp1Cert_m73_84_102 = true := by rfl

def hp1Cert_m73_84_105 : List CertTree :=
[(B 0x403f3c3a3633312e2d2a 99 (X 0x665d5854524f484534 (LeafCert.inExtraNotLoss 0x1060848900000000000 1 [])) (K 0x4e4c49464543423d2b)),(B 0x483934 87 (P 0x605d5854524f4e4b4542403f3c) (X 0x49436c5e4f4e4c46423f3a37 (LeafCert.neither [44,29] [(51,[(-61,-1)])] [44,29] [[(44,1),(51,1),(59,1),(65,1),(66,1),(72,1)],[(29,1),(50,1),(51,-1),(59,-1),(65,-1),(72,-1),(81,1),(87,1)]] 0x1060808100000000000 1 [(-61,-3)]))),(B 0x3f3c3633312e2d2a 99 (P 0x5452514e4b484543423d2b) (P 0x725d5b546760524f4b4645433d34))]

theorem checkHp1_m73_84_105 : checkKAll (-73) (116) 84 105 (Nat.land 0x1200248009000000000000000000000 (rangeMask 84 105)) (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 105)) (-73))))) (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) hp1Cert_m73_84_105 = true := by rfl

def hp1Cert_m73_84_117 : List CertTree :=
[(B 0x6c403c37342e2b28 105 (B 0x4b433f 99 (B 0 102 (K 0x464542) (P 0x514e4542)) (P 0x4c48)) (P 0x61524e4b433f)),(P 0x6c5d54514f4b48464543423f3c3a36342e2d2b),(K 0x605d524f464543423f3d3c3a3736342e2d2b),(B 0x665a54525167644e4b483f3c36332e2d27 102 (P 0x40) (P 0x3a))]

theorem checkHp1_m73_84_117 : checkKAll (-73) (128) 84 117 (Nat.land 0x1200248009000000000000000000000 (rangeMask 84 117)) (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 117)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 117)) (-73))))) (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) hp1Cert_m73_84_117 = true := by rfl

def hp1Cert_m73_84_120 : List CertTree :=
[(B 0x6f403d36342e2b28272524211f1c1b 102 (P 0x4e4b45423f3c) (B 0x544e453f 99 D (P 0x43423733))),(B 0x392e2d251f 87 (B 0x6354756c66645e524f48403c33 102 (K 0) (P 0x49)) (B 0x81513d342b24 102 (P 0x54524f4e4b48463a) (X 0x676160524f4e4c4b463a3321 (LeafCert.neither [44,14] [] [44,14] [[(44,1),(51,1),(59,1),(66,1),(80,1),(87,1)],[(14,1),(29,1),(50,1),(81,1),(96,1),(117,1)]] 0x20000100830004080c100020004000 1 [])))),(B 0x8539342e251f 87 (B 0x466c66645e524f48403c33 102 (X 0x37 (LeafCert.neither [21,57] [(39,[(-81,1)])] [21,57] [[(21,1),(39,1),(54,1),(77,1),(95,1),(110,1)],[(39,1),(57,1),(59,1),(72,1),(77,1),(92,1)]] 0x4000800020000040008000200000 1 [(-81,-4)])) (P 0x4e493a)) (B 0x813d2b 102 (P 0x4e4c4b48463a) (X 0x42765148726d604f4c4b463a (LeafCert.neither [65,44] [(14,[(-76,-1)])] [65,44] [[(14,-1),(29,1),(35,-1),(65,1),(66,1),(81,-1),(87,1),(117,-1)],[(14,1),(29,-1),(35,1),(44,1),(51,1),(66,-1),(72,1),(80,1),(81,1),(117,1)]] 0x8101020008100000000000 1 [])))),(B 0x8527211f1e1b 105 (P 0x54524b4845423f3c36332e2d) (B 0x2e 99 (B 0x4c756c5b514f4b484543423f3c36332d25 102 (P 0x2b) (X 0 LeafCert.inExtraK0)) (B 0x544e4b453f7c736d6c67525148433425 102 (K 0x2b28) (K 0x2b28))))]

theorem checkHp1_m73_84_120 : checkKAll (-73) (131) 84 120 (Nat.land 0x1200248009000000000000000000000 (rangeMask 84 120)) (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 84) (Nat.shiftLeft 1 120)) (-73))))) (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) hp1Cert_m73_84_120 = true := by rfl

def hp0Cert_m73_84 : List (List CertTree) := [hp1Cert_m73_84_87,hp1Cert_m73_84_99,hp1Cert_m73_84_102,hp1Cert_m73_84_105,hp1Cert_m73_84_117,hp1Cert_m73_84_120]

theorem checkHp0_m73_84 : checkHp0Cert (-73) 0x1200248009000000000000000000000 84 (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) [87,99,102,105,117,120] hp0Cert_m73_84 = true := by
  unfold hp0Cert_m73_84
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m73_84_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m73_84_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m73_84_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m73_84_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m73_84_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m73_84_120 ?_
  rfl

def hp0Cert_m73_87 : List (List CertTree) :=
[[],[(P 0x605d5452514f4e4b484342403f393736343331)],[(K 0x4f4c4b4946454342403f),(B 0x4288403f3c3a37312e2d2b2a282725241c19 99 (P 0x4f4e4b4845433d) (P 0x52514e4c4b45433d))],[(P 0x54524f4e4b454342403f39),(P 0x54524f4e4b454342403f39)],[(B 0x403d34312b2a28271f 105 (B 0x4f3c39332d 102 (P 0x4b45423f3a3736) (P 0x4b494645423f3a3621)) (P 0x766752514f4b48433f3c392d)),(P 0x4e4c4946454342403f3d3c363433312d2b282724),(P 0x4e4c49464342403f3d3c),(B 0x403f3c312b282724 99 (B 0x54514f4e4b45423634332a 105 (B 0 102 (K 0) (P 0x37)) (P 0x3d)) (B 0x58544e4b427361524334 105 (B 0x3d 102 (P 0x37) (X 0 LeafCert.inExtraK0)) (P 0x463d)))]]

theorem checkHp0_m73_87 : checkHp0Cert (-73) 0x1200248009000000000000000000000 87 (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) [99,102,105,117,120] hp0Cert_m73_87 = true := by rfl

def hp0Cert_m73_99 : List (List CertTree) :=
[[],[],[(B 0x403c3a37 105 (P 0x5a54524e4b4543423f3d39) (P 0x4f4e4c4b484543423f3d)),(P 0x54514f4e4c4b4645423f)],[(B 0x544e4b484542403f3c 105 (K 0x4946433d) (K 0x4946433a)),(B 0x7639342e2d25 102 (X 0x67666354524845403c28 (LeafCert.neitherK0 [(92,[(-66,-1),(-63,1),(-60,-1)]),(74,[(-66,-1),(-60,-1),(-48,2),(-46,1),(-43,1),(-42,-1)]),(72,[(-66,1),(-60,1),(-48,-1),(-46,-1),(-43,-1)]),(57,[(-48,1),(-46,1)]),(30,[(-60,-1)]),(65,[(-48,-1)]),(54,[(-66,1)])])) (X 0x516761604f4e4c463d3a372b28 (LeafCert.neither [29,72,51] [(65,[(-61,-1),(-54,1)]),(59,[(-61,1)])] [29,72,51] [[(29,1),(35,1),(44,-1),(65,-1),(81,-1),(87,-1),(96,1),(117,1)],[(59,1),(65,1),(66,1),(72,1),(80,1),(87,1)],[(51,1),(57,1),(59,-1),(65,-1),(66,-1),(74,1),(87,-1),(95,1)]] 0x800105000208000000000000 1 [(-61,-2),(-54,3)]))),(B 0x544e4b4845423f3c 105 (X 0x466c665249 LeafCert.inExtraK0) (P 0x514946433d3a))]]

theorem checkHp0_m73_99 : checkHp0Cert (-73) 0x1200248009000000000000000000000 99 (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) [102,105,117,120] hp0Cert_m73_99 = true := by rfl

def hp0Cert_m73_102 : List (List CertTree) :=
[[],[(P 0x5d5452514f4e4b48454342403f3d)],[(K 0x4c4b494846454342403f3d3c2e2d2524),(K 0x605d54514e4b4846454342403f3d3c3634332e2d2b2824)]]

theorem checkHp0_m73_102 : checkHp0Cert (-73) 0x1200248009000000000000000000000 102 (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) [105,117,120] hp0Cert_m73_102 = true := by rfl

def hp0Cert_m73_105 : List (List CertTree) :=
[[(X 0x544f4e4b4846454342 (LeafCert.neither [57] [(72,[(-48,1)])] [72] [[(57,1),(66,1),(71,1),(72,2),(74,-1),(77,1),(80,1),(81,1),(86,1),(92,1),(95,1)]] 0 1 [(-48,1)]))]]

theorem checkHp0_m73_105 : checkHp0Cert (-73) 0x1200248009000000000000000000000 105 (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) [117,120] hp0Cert_m73_105 = true := by rfl

def hp0Cert_m73_117 : List (List CertTree) :=
[[]]

theorem checkHp0_m73_117 : checkHp0Cert (-73) 0x1200248009000000000000000000000 117 (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) [120] hp0Cert_m73_117 = true := by rfl

def hp0Cert_m73_120 : List (List CertTree) :=
[]

theorem checkHp0_m73_120 : checkHp0Cert (-73) 0x1200248009000000000000000000000 120 (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) [] hp0Cert_m73_120 = true := by rfl

def treeCert_m73 : List (List (List CertTree)) := [hp0Cert_m73_84,hp0Cert_m73_87,hp0Cert_m73_99,hp0Cert_m73_102,hp0Cert_m73_105,hp0Cert_m73_117,hp0Cert_m73_120]

theorem checkTree_m73 : checkForSCert (-73) (inExtraK0 (-73)) (inExtra (-73)) (inLoss (-73)) treeCert_m73 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-73 : Int))) = 0x1200248009000000000000000000000 := by rfl
  have hA : (Nat.land 0x1200248009000000000000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200248009000000000000000000000 = [84,87,99,102,105,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m73
  refine checkForSCertLoop_cons checkHp0_m73_84 ?_
  refine checkForSCertLoop_cons checkHp0_m73_87 ?_
  refine checkForSCertLoop_cons checkHp0_m73_99 ?_
  refine checkForSCertLoop_cons checkHp0_m73_102 ?_
  refine checkForSCertLoop_cons checkHp0_m73_105 ?_
  refine checkForSCertLoop_cons checkHp0_m73_117 ?_
  refine checkForSCertLoop_cons checkHp0_m73_120 ?_
  rfl

def hp0Cert_m72_74 : List (List CertTree) :=
[[(P 0x4c4b494842403d3a39),(P 0x4c4846454342403f3a39363433)],[(B 0x44413936352e2c2b2a27252322 102 (P 0x3f3021) D),(P 0x4a49454442413d3b3935332e2a2825)],[(B 0x70534d4b483e39342a252423221b1a16 102 (P 0x42332d1e) D),(B 0x4c4845403e3d393734332e2b2a28252423221f 102 (P 0x1e) D),(P 0x413e3b3a39383734),(P 0x524f4d493e3d3b39383734)],[(B 0x6053524b4842392a272522201b171312 102 (P 0x302d211e) D),(B 0x51423a39352b2a29201c1b1917 77 (P 0x2e) (P 0x4c433d37332e2825221f)),(B 0x5144423a3935342b2a29201c1b1917 77 (P 0x2e) (P 0x4c49433d332e282522)),(B 0x4d483e39342a2422201b17161312 102 (P 0x302d291e) D)]]

theorem checkHp0_m72_74 : checkHp0Cert (-72) 0x900840004024000000000000000000 74 (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) [77,86,102,107,116,119] hp0Cert_m72_74 = true := by rfl

def hp0Cert_m72_77 : List (List CertTree) :=
[[(P 0x524f4e4b48454342403f3d3c3a373433302e2d282524221f)],[(B 0x4f4544434241403c3a373534332e29282423221f1c 86 D (X 0x36 LeafCert.inExtraK0))],[(B 0x74736d524f4c4b43403f3e3c3b34302c2b28272523221f1a191613 102 (P 0x2015) D),(B 0x4d4543423e3c3b383734302e29252221201f1a16 86 (P 0x36) (P 0x4b3d36)),(B 0x634c73524f4b43403e3c3b36342c2b28272523221f1e1a191613 102 (X 0x2d15 LeafCert.inExtraK0) D)],[(B 0x644a483c37363529272522201e 102 (P 0x433f3d3b24) D),(B 0x4b49403d3c38373635342b282722201f1e 102 (P 0x3321) D),(B 0x53483e3c342725201e171615 102 (P 0x454333302921) D)]]

theorem checkHp0_m72_77 : checkHp0Cert (-72) 0x900840004024000000000000000000 77 (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) [86,102,107,116,119] hp0Cert_m72_77 = true := by rfl

def hp0Cert_m72_86 : List (List CertTree) :=
[[],[(K 0x4a49474645444241403b3a373635292827231f)],[(X 0x4e45403f3e3d3b3a3837201f (LeafCert.inLossNotExtra [50,35] [(65,[(-37,1)])] [50,65] [[(50,1),(66,1),(80,1)],[(35,1),(51,1),(65,2),(81,1),(95,1)]])),(B 0x4f49433f3e3d3c3b3a383634302c2b28272523221f1a 102 (K 0x45) D)],[(B 0x5e52474544433f3a373635342e2b2928272220 102 (P 0x23) D),(B 0x64535147433f3e3a3735342927252220 102 (P 0x4c2c) D)]]

theorem checkHp0_m72_86 : checkHp0Cert (-72) 0x900840004024000000000000000000 86 (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) [102,107,116,119] hp0Cert_m72_86 = true := by rfl

def hp0Cert_m72_102 : List (List CertTree) :=
[[],[(K 0x524d4441)],[(P 0x4f4e4c4a49474645444341403a3837353433),(P 0x53514e4d4a474643413e3a373428)]]

theorem checkHp0_m72_102 : checkHp0Cert (-72) 0x900840004024000000000000000000 102 (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) [107,116,119] hp0Cert_m72_102 = true := by rfl

def hp0Cert_m72_107 : List (List CertTree) :=
[]

theorem checkHp0_m72_107 : checkHp0Cert (-72) 0x900840004024000000000000000000 107 (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) [116,119] hp0Cert_m72_107 = true := by rfl

def hp0Cert_m72_116 : List (List CertTree) :=
[]

theorem checkHp0_m72_116 : checkHp0Cert (-72) 0x900840004024000000000000000000 116 (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) [119] hp0Cert_m72_116 = true := by rfl

def hp0Cert_m72_119 : List (List CertTree) :=
[]

theorem checkHp0_m72_119 : checkHp0Cert (-72) 0x900840004024000000000000000000 119 (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) [] hp0Cert_m72_119 = true := by rfl

def treeCert_m72 : List (List (List CertTree)) := [hp0Cert_m72_74,hp0Cert_m72_77,hp0Cert_m72_86,hp0Cert_m72_102,hp0Cert_m72_107,hp0Cert_m72_116,hp0Cert_m72_119]

theorem checkTree_m72 : checkForSCert (-72) (inExtraK0 (-72)) (inExtra (-72)) (inLoss (-72)) treeCert_m72 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-72 : Int))) = 0x900840004024000000000000000000 := by rfl
  have hA : (Nat.land 0x900840004024000000000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x900840004024000000000000000000 = [74,77,86,102,107,116,119] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m72
  refine checkForSCertLoop_cons checkHp0_m72_74 ?_
  refine checkForSCertLoop_cons checkHp0_m72_77 ?_
  refine checkForSCertLoop_cons checkHp0_m72_86 ?_
  refine checkForSCertLoop_cons checkHp0_m72_102 ?_
  refine checkForSCertLoop_cons checkHp0_m72_107 ?_
  refine checkForSCertLoop_cons checkHp0_m72_116 ?_
  refine checkForSCertLoop_cons checkHp0_m72_119 ?_
  rfl

end Gk04
