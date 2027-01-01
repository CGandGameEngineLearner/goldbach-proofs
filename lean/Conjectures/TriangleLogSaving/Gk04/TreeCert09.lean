import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m31_42_57 : List CertTree :=
[]

theorem checkHp1_m31_42_57 : checkKAll (-31) (68) 42 57 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_57 = true := by rfl

def hp1Cert_m31_42_60 : List CertTree :=
[(K 0x6f6763615b585552)]

theorem checkHp1_m31_42_60 : checkKAll (-31) (71) 42 60 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 60)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_60 = true := by rfl

def hp1Cert_m31_42_66 : List CertTree :=
[(P 0x4b4948),(P 0x5e5d5b58)]

theorem checkHp1_m31_42_66 : checkKAll (-31) (77) 42 66 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_66 = true := by rfl

def hp1Cert_m31_42_81 : List CertTree :=
[(P 0x5e5d5b5855514f4c4b49484645433d),(P 0x575552),(P 0x635e5b5554514f4c4b49484645433d)]

theorem checkHp1_m31_42_81 : checkKAll (-31) (92) 42 81 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 81)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_81 = true := by rfl

def hp1Cert_m31_42_96 : List CertTree :=
[(B 0x583d3a3736342e 66 (P 0x5755545148463c3933) (P 0x5b52514c4b484645423933)),(B 0x4e49403a37342e 57 (P 0x70675e5d5852514b48423d) (B 0x5848423d3c 66 (P 0x5752514f4c464539) (P 0x635d54524f4c4b453933))),(P 0x7c69666352514f4e4945403c3a39373634),(B 0x584b3d3c3a3736342e 66 (P 0x645e5d54514c4846453933) (P 0x615e57554c494846423933))]

theorem checkHp1_m31_42_96 : checkKAll (-31) (107) 42 96 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 96)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_96 = true := by rfl

def hp1Cert_m31_42_102 : List CertTree :=
[(B 0x5846433f3734 81 (P 0x4e3d3c39) (B 0x615b 66 (P 0x4e4b49403c) (B 0 60 (K 0x5d5554524e4c4536) (K 0x519164604e493a36)))),(B 0x5d8e67645b58554e4946433f37 66 (P 0x5740) (B 0x4b3c 81 D (K 0))),(P 0x514c4b494846454342403f),(P 0x544f4b494643),(B 0xa0483936343130 57 (P 0x605d54514e45423f3c37) (B 0x58493c37 81 (P 0x3d) (B 0x4f42 66 (B 0x5d88695e5146 60 (P 0x3a) (X 0 LeafCert.inExtraK0)) (P 0x69635e4b46))))]

theorem checkHp1_m31_42_102 : checkKAll (-31) (113) 42 102 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_102 = true := by rfl

def hp1Cert_m31_42_105 : List CertTree :=
[(B 0 60 (P 0x6361605d58574e4b4945403f3c) (P 0x908d82816761605d58574e493f37)),(P 0x524e4b46454342403f3c),(P 0x4e4c49464543423f),(P 0x4e4c49464543423f),(B 0x573f363330 60 (B 0x644e4540 57 (B 0x67605149434234 66 D (P 0x61)) (P 0x5b544b975852434234)) (B 0x815b8766645d4e494540 57 (P 0x42) (P 0x5842))),(B 0x31302d2a 96 (P 0x61605d54514b4542a04e483f3c39362e) (B 0xa0362e 81 (B 0x8885827f57423f3c 57 (P 0x4334) (P 0x61605d4634)) (B 0 66 (P 0x918e8a7f6657514f4c3d) (B 0x4c 57 (P 0x498e7269584b34) (P 0x7f69615b4b46433c34)))))]

theorem checkHp1_m31_42_105 : checkKAll (-31) (116) 42 105 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 105)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 105)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_105 = true := by rfl

def hp1Cert_m31_42_117 : List CertTree :=
[(B 0x9c514643423f34302d 66 (P 0x4c493d3c3a) (B 0xa067554e3c 60 (P 0x2b) (B 0x4c4936 81 D (B 0 96 D (K 0))))),(B 0x433f373634302d 57 (P 0x998a85766460454233) (B 0x4e4945423a33 81 (P 0x96615d4b) (B 0x6076643d 66 (P 0x31) (B 0 96 D (K 0))))),(P 0x54524f433f3d),(P 0x403f),(B 0x554643423f3734302d 66 (P 0x31) (B 0x4e3c 81 (P 0x4b3d) (B 0x3d 96 (P 0x2e) (B 0 60 (K 0x4c4945362b) (X 0x49362b (LeafCert.neither [47,32] [(21,[(-70,-1)])] [47,32] [[(21,1),(47,1),(51,-1),(66,1),(77,-1),(81,1),(92,1),(107,1)],[(21,1),(32,1),(81,1),(92,1),(96,1),(107,1)]] 0x801100200000000000100200000 1 [])))))),(B 0x302d27 96 (P 0x4846432e) (B 0 81 (P 0x5854514e4b42a09794574845) (B 0 66 (P 0x66636157545251433d3a373431) (P 0x5854514e4542a09d948887573d3c))))]

theorem checkHp1_m31_42_117 : checkKAll (-31) (128) 42 117 (Nat.land 0x200241000200041200040000000000 (rangeMask 42 117)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 117)) (-31))))) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) hp1Cert_m31_42_117 = true := by rfl

def hp0Cert_m31_42 : List (List CertTree) := [hp1Cert_m31_42_57,hp1Cert_m31_42_60,hp1Cert_m31_42_66,hp1Cert_m31_42_81,hp1Cert_m31_42_96,hp1Cert_m31_42_102,hp1Cert_m31_42_105,hp1Cert_m31_42_117]

theorem checkHp0_m31_42 : checkHp0Cert (-31) 0x200241000200041200040000000000 42 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [57,60,66,81,96,102,105,117] hp0Cert_m31_42 = true := by
  unfold hp0Cert_m31_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m31_42_117 ?_
  rfl

def hp0Cert_m31_57 : List (List CertTree) :=
[[],[(P 0x4e4c4b494846)],[(P 0x695e5b8885847f7e70676461605d58514c494643403f3d373634)],[(P 0x5d5451)],[(B 0x6758555146433f3d3a3734312d2b2825 96 (P 0x5d4c4b24) (B 0x8a6461605d4e4c24 66 (P 0x27) (B 0x3c 81 (K 0x6348) (K 0x4833)))),(B 0x8d786660524f4e4c494543423f3c3a373433 81 D (K 0x57)),(P 0x605e5b52514e4b4948464342403f3d3c3a373634),(B 0x696461605b514f4e4c4946433f3d3c3a373431302e2a2825 66 (P 0x27) (P 0x45))],[(P 0x82675d58524e4943423f3d3a373433302e2b2825),(B 0x61885d5851433c37343330 60 (P 0x31) D),(P 0x9c91888767665d58575148433c343330),(P 0x918d64615d585552514e49433f3c3a363433302d24)],[(B 0x3a37 105 (P 0x5b55948d8784825d585243) (B 0x4b918e85675851433f 102 (P 0x46) (P 0x875d49))),(P 0x524c4946454340),(P 0x8d645551494543),(B 0x8767585552514543 81 (P 0x63) (P 0x4b))]]

theorem checkHp0_m31_57 : checkHp0Cert (-31) 0x200241000200041200040000000000 57 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [60,66,81,96,102,105,117] hp0Cert_m31_57 = true := by rfl

def hp0Cert_m31_60 : List (List CertTree) :=
[[],[(P 0x605e5d57524f4e4542403f3d3c3a393736)],[(P 0x6f69666361605d524e4b4948),(K 0x6361605e5b5554524e4948)],[(P 0x75676664615d52514e4b49403f3a3736),(P 0x75666463615d524e4b494642393736)],[(P 0x5b55514f4e4c4b4946),(P 0x3937),(B 0x6657524e49484643403f3c3a3733302e2b 81 (P 0x4c4b36) (X 0x61544f4b42 LeafCert.inExtraK0)),(P 0x614c8d8a7e6f675d58514e43423f3c)],[(B 0x3f3c3633302d2b 105 (B 0x88675d58575143 102 (B 0x644e4931 81 D (P 0x523d)) (P 0x4f45403a31)) (B 0x544e8e554f4b49402e 96 (B 0x52 102 (B 0 81 (K 0) (P 0x4c)) (P 0x46)) (P 0x5d52))),(K 0x877f69615b4f4e4b4945403f3d3a),(K 0x877f69615b4f4e4b4945403f3d3a),(B 0x468e857e64605d51493f3d 96 (B 0x61 81 (P 0x4c) (X 0 LeafCert.inExtraK0)) (B 0x6961 81 D (K 0))),(P 0x6f675d585752514b4543423f3d)]]

theorem checkHp0_m31_60 : checkHp0Cert (-31) 0x200241000200041200040000000000 60 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [66,81,96,102,105,117] hp0Cert_m31_60 = true := by rfl

def hp0Cert_m31_66 : List (List CertTree) :=
[[(P 0x5e5b5554524f4e4c49484542),(B 0x6964848175605d4e4b4945423f3a39333130 81 (P 0x37) (X 0x543d (LeafCert.neither [50,21] [(51,[(-51,1)])] [50,21] [[(50,1),(51,1),(80,1),(81,1),(86,1),(87,1)],[(21,1),(51,1),(57,1),(80,1),(110,1),(116,1)]] 0xc30000000c000000000000 1 [(-51,-3)])))],[(B 0x67605d58514e423f3c3a31302d2a 96 (P 0x726966646354524b4543) (P 0x8d8a6d69635245432e))],[(B 0x4f4e 96 (P 0x52) (P 0x615b))]]

theorem checkHp0_m31_66 : checkHp0Cert (-31) 0x200241000200041200040000000000 66 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [81,96,102,105,117] hp0Cert_m31_66 = true := by rfl

def hp0Cert_m31_81 : List (List CertTree) :=
[[(P 0x63615e5d)],[],[(P 0x555452514f4e4b)]]

theorem checkHp0_m31_81 : checkHp0Cert (-31) 0x200241000200041200040000000000 81 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [96,102,105,117] hp0Cert_m31_81 = true := by rfl

def hp0Cert_m31_96 : List (List CertTree) :=
[[],[(P 0x84817e78726f696663605e5d584b)],[(B 0x7869635e5754514e 105 (P 0x584f) (P 0x524f))]]

theorem checkHp0_m31_96 : checkHp0Cert (-31) 0x200241000200041200040000000000 96 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [102,105,117] hp0Cert_m31_96 = true := by rfl

def hp0Cert_m31_102 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m31_102 : checkHp0Cert (-31) 0x200241000200041200040000000000 102 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [105,117] hp0Cert_m31_102 = true := by rfl

def hp0Cert_m31_105 : List (List CertTree) :=
[]

theorem checkHp0_m31_105 : checkHp0Cert (-31) 0x200241000200041200040000000000 105 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [117] hp0Cert_m31_105 = true := by rfl

def hp0Cert_m31_117 : List (List CertTree) :=
[]

theorem checkHp0_m31_117 : checkHp0Cert (-31) 0x200241000200041200040000000000 117 (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) [] hp0Cert_m31_117 = true := by rfl

def treeCert_m31 : List (List (List CertTree)) := [hp0Cert_m31_42,hp0Cert_m31_57,hp0Cert_m31_60,hp0Cert_m31_66,hp0Cert_m31_81,hp0Cert_m31_96,hp0Cert_m31_102,hp0Cert_m31_105,hp0Cert_m31_117]

theorem checkTree_m31 : checkForSCert (-31) (inExtraK0 (-31)) (inExtra (-31)) (inLoss (-31)) treeCert_m31 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-31 : Int))) = 0x200241000200041200040000000000 := by rfl
  have hA : (Nat.land 0x200241000200041200040000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x200241000200041200040000000000 = [42,57,60,66,81,96,102,105,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m31
  refine checkForSCertLoop_cons checkHp0_m31_42 ?_
  refine checkForSCertLoop_cons checkHp0_m31_57 ?_
  refine checkForSCertLoop_cons checkHp0_m31_60 ?_
  refine checkForSCertLoop_cons checkHp0_m31_66 ?_
  refine checkForSCertLoop_cons checkHp0_m31_81 ?_
  refine checkForSCertLoop_cons checkHp0_m31_96 ?_
  refine checkForSCertLoop_cons checkHp0_m31_102 ?_
  refine checkForSCertLoop_cons checkHp0_m31_105 ?_
  refine checkForSCertLoop_cons checkHp0_m31_117 ?_
  rfl

def hp1Cert_m30_32_60 : List CertTree :=
[(B 0x615a524f4e4c 47 (P 0x55) (P 0x6457)),(B 0x615e5a585452 47 (P 0x55) (X 0 LeafCert.inExtraK0)),(P 0x51),(P 0x55544c),(B 0x856865534e 47 (B 0 35 (P 0x64614b) (B 0x61574b 44 (B 0 51 D (X 0 LeafCert.inExtraK0)) (P 0x54))) (P 0x63))]

theorem checkHp1_m30_32_60 : checkKAll (-30) (62) 32 60 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 60)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_60 = true := by rfl

def hp1Cert_m30_32_65 : List CertTree :=
[]

theorem checkHp1_m30_32_65 : checkKAll (-30) (67) 32 65 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 65)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (peelOutside (67) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_65 = true := by rfl

def hp1Cert_m30_32_74 : List CertTree :=
[(B 0x625e5d4f4544434240 51 (P 0x4d) (P 0x6754)),(P 0x565452504e4c484544),(B 0x5554524d4c46454440 60 (P 0x4e) D)]

theorem checkHp1_m30_32_74 : checkKAll (-30) (76) 32 74 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 74)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 74)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 74)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_74 = true := by rfl

def hp1Cert_m30_32_77 : List CertTree :=
[(B 0x6153524a494845424140 44 D (P 0x6446)),(P 0x524a494846454140),(P 0x875f5e5a5756534f),(P 0x524a4846454140),(B 0x5e4a4845424140 51 (P 0x4d) (P 0x6753))]

theorem checkHp1_m30_32_77 : checkKAll (-30) (79) 32 77 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 77)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_77 = true := by rfl

def hp1Cert_m30_32_80 : List CertTree :=
[(B 0x5d5245423e39 60 (B 0x68615c5a504e48 44 D (P 0x40)) D),(B 0x403e 60 (B 0x8f88685c5a504e4a42 35 D (B 0 47 (P 0x6457) (B 0x57 51 D (B 0 59 D (B 0 65 D (X 0 LeafCert.inExtraK0)))))) D),(P 0x5e5d55544c4645),(P 0x514d4c),(P 0x54504e4c4a),(P 0x524c4645),(B 0x403e39 60 (P 0x685e5c5a504e4a42) D),(B 0x4a45423e39 60 (P 0x4b48) D)]

theorem checkHp1_m30_32_80 : checkKAll (-30) (82) 32 80 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 80)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_80 = true := by rfl

def hp1Cert_m30_32_81 : List CertTree :=
[(B 0x8266403c39 60 (P 0x57544f4b48) D),(B 0x4c4b46 60 (P 0x574e) D),(P 0x7367635e514b4645),(B 0x665f524c 60 (P 0x4e) D),(B 0x927e694c4b4645403d 60 (B 0x574e 47 D (B 0 59 D (B 0 65 (P 0x52) (X 0 LeafCert.inExtraK0)))) D),(P 0x5e534f4b4a41),(B 0x473e39 60 (B 0x5c504b 65 (P 0x6e69645f5a5752) (B 0x68625f5a 47 (P 0x4842) (P 0x4e4842))) D)]

theorem checkHp1_m30_32_81 : checkKAll (-30) (83) 32 81 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 81)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 81)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 81)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_81 = true := by rfl

def hp1Cert_m30_32_84 : List CertTree :=
[(B 0x6651484539 74 (P 0x4d4443403f) (B 0x69615d40 44 D (B 0x493f 51 (P 0x46) (P 0x645754)))),(P 0x8262403f3a),(B 0x685149403f3a 35 (P 0x584f4c45) (B 0x5857 60 (P 0x7f7069605e52) (B 0x48925e4f 65 D (B 0x63 51 (P 0x3d) (B 0 59 (P 0x43) (K 0)))))),(P 0x4e45),(B 0x68605a52514948 35 D (P 0x8e544f)),(B 0x8b626056524d44403f3a 59 (P 0x88635e5d4e) (B 0x805d 47 D (B 0x4c39 60 (P 0x46) (B 0x42 35 D (B 0 51 (P 0x47) (B 0 65 (P 0x3d) (K 0))))))),(B 0x9a66514a484133 74 (P 0x575352) (B 0x5f539468 51 (P 0x57443f39) (B 0x579560 60 (P 0x46) (B 0x6542 44 (P 0x4e36) (B 0x36 35 D (B 0 59 D (B 0 65 (P 0x3d) (K 0)))))))),(B 0x3e3330 35 D (B 0x3f37 74 (P 0x64625c56524d403a3634) (B 0x504734 47 (P 0x8c6766585751403931) (B 0x806662615c51484039 60 (P 0x4642) (P 0x4642))))),(B 0x39 44 D (B 0x5745433f 47 D (B 0x514842 77 (P 0x6766605341) (B 0x6660 65 (P 0x46) (P 0x6749)))))]

theorem checkHp1_m30_32_84 : checkKAll (-30) (86) 32 84 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 84)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_84 = true := by rfl

def hp1Cert_m30_32_87 : List CertTree :=
[(P 0x514e),(B 0x514540 35 (P 0x61554c4948) (B 0x4c48 60 (P 0x5a) D)),(P 0x58),(B 0x6460 35 (P 0x51) D),(P 0x696460),(B 0x5f564c 60 (P 0x65) D),(B 0x565552514d45 35 (P 0x43) (B 0 60 (P 0x7865) D)),(B 0x5047453c 35 (P 0x666152514843) (B 0x48 60 (P 0x6856) D)),(B 0x4b 47 D (B 0 35 (B 0x5251423c 44 (P 0x3f) (P 0x45)) (B 0x573c 60 (B 0x5c 80 (P 0x56503a) (B 0x7c693a 59 (P 0x7f644f) (P 0x4e))) D))),(P 0x514e)]

theorem checkHp1_m30_32_87 : checkKAll (-30) (89) 32 87 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 87)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 87)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_87 = true := by rfl

def hp1Cert_m30_32_95 : List CertTree :=
[(B 0x2f2e2b2a 74 (B 0x53944d4c4b48413d3931 59 D (P 0x4f)) (B 0 77 (B 0x524b4a4948413a39 80 D (P 0x4643)) (B 0x52 51 (B 0x9e5345443e3938 60 (P 0x4c4741) (P 0x5f5e5d4841)) (B 0x5338 60 (B 0x5e489b4d4b4741 44 (P 0x4c) (P 0x4c31)) (B 0x504b41 84 (B 0xa39e6059 87 (P 0x69a06857513c) (P 0x4c3f3933)) D))))),(B 0x3f2f 60 (B 0x684e4d413b 81 (P 0x4745424039) (B 0x975a454239 51 (P 0x47) (B 0 77 (P 0x4637) (B 0 80 (B 0x5c50 47 (P 0x5534) (B 0x34 59 D (X 0 LeafCert.inExtraK0))) (B 0x5c50 47 (B 0x5534 59 (X 0 LeafCert.inExtraK0) (P 0x40)) (B 0x5534 59 (P 0x40) (X 0 LeafCert.inExtraK0))))))) D),(B 0x544c46453d393733312f 59 (P 0x9a615c51484340) (P 0x857d615d55534340)),(P 0x514c4645423e3d39),(B 0x644f4948 60 (P 0x47) D),(P 0x4d494847464542),(B 0x5e54534d4c453d393837 60 (P 0x473b) D),(B 0x81675f544a453d393733 60 (P 0x504e4c413b) D),(B 0x54453d39332f 59 (P 0x9a8567645c5553484340) (P 0x67645d5c5553464340)),(B 0x4b453938 60 (P 0x504c484741) D),(B 0x3f3833302f 44 (P 0x52373634) (B 0x37362b 60 (P 0x3b) (B 0x68554d4642 47 (P 0x53483931) (P 0x694839)))),(B 0x504d413c3834 77 (P 0x8f806658493d) (B 0x493d 84 (P 0x36) (B 0x51 60 (P 0x47) D)))]

theorem checkHp1_m30_32_95 : checkKAll (-30) (97) 32 95 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 95)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_95 = true := by rfl

def t_m30_32_96_0 : CertTree := (B 0x312e2b2a 87 (P 0x605a548c5d514e4b453c37363433) (B 0x2d 44 (B 0x4b37363433 59 (P 0x5d55484542) (P 0x5e5d55514e)) (B 0 84 (P 0x5d4b4845423f3a3736343330) (B 0 60 (B 0x524a 74 (P 0x86685d563d) (B 0x69683d 59 (P 0x3f) (P 0x6561948c894c))) D))))
theorem ct_m30_32_96_0 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 35 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_96_0 = true := by rfl
def t_m30_32_96_1 : CertTree := (B 0x6254514c4842403f3c37 60 (P 0x4e) D)
theorem ct_m30_32_96_1 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 44 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_96_1 = true := by rfl
def t_m30_32_96_2 : CertTree := (B 0x5a4b423d3c36 65 (P 0x518f88736652) (B 0x5d5245 60 (P 0x696148) (P 0x6148)))
theorem ct_m30_32_96_2 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 47 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_96_2 = true := by rfl
def t_m30_32_96_3 : CertTree := (P 0x514f8e625a534b423d3c)
theorem ct_m30_32_96_3 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 51 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_96_3 = true := by rfl
def t_m30_32_96_4 : CertTree := (B 0x635348 60 (P 0x4f4e) (B 0x604e 44 D D))
theorem ct_m30_32_96_4 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 59 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_96_4 = true := by rfl
def t_m30_32_96_5 : CertTree := (B 0x8c684a 47 D (B 0x61857d78654e42 44 (P 0x58) (P 0x4c)))
theorem ct_m30_32_96_5 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 60 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_96_5 = true := by rfl
def t_m30_32_96_6 : CertTree := (B 0x676461524d 44 (P 0x55) D)
theorem ct_m30_32_96_6 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 65 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_6 = true := by rfl
def t_m30_32_96_7 : CertTree := (B 0x4c443c 47 (P 0x5a4b42) (B 0x7e5d5a42 60 (P 0x46) D))
theorem ct_m30_32_96_7 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 74 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_7 = true := by rfl
def t_m30_32_96_8 : CertTree := (P 0x4a423d3c)
theorem ct_m30_32_96_8 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 77 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_8 = true := by rfl
def t_m30_32_96_9 : CertTree := (B 0x3e3c 74 (B 0x8072655250439a5a4c36 60 (P 0x46) D) (B 0x3a 51 (P 0x5d429e4d47) (B 0x47 77 (P 0x3d37) (B 0x62 65 (P 0x7473665f5236) (B 0x5f 44 (B 0x6636 60 (P 0x9468605c50) (P 0x54504c48)) (B 0x58949184604c36 60 (P 0x46) D))))))
theorem ct_m30_32_96_9 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 80 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_9 = true := by rfl
def t_m30_32_96_10 : CertTree := (B 0x5a4b423d3c36 77 (P 0x4a4637) (B 0x37 74 (P 0x4948453a) (B 0 65 (B 0x658f757366 60 (P 0x5c574840) (P 0x4f4840)) (P 0x615e575245))))
theorem ct_m30_32_96_10 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 81 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_10 = true := by rfl
def t_m30_32_96_11 : CertTree := (B 0x666048423f3c37 60 (P 0x4e4a) (P 0x52))
theorem ct_m30_32_96_11 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 84 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_11 = true := by rfl
def t_m30_32_96_12 : CertTree := (B 0x3c3734 47 (B 0x9468 81 (P 0x5a4b) (P 0x4b42)) (B 0 81 (P 0x4b42403d) (B 0 80 (B 0x9a5048433e 60 (P 0x56) (B 0x5f5c 84 (P 0x665142) D)) (B 0 74 (B 0x959488569a5d5144 51 (P 0x53) (B 0x58 59 D (B 0 60 (P 0x46) (B 0 84 (P 0x36) D)))) (B 0x945d 65 (B 0x664d4b48 60 (P 0x655a) (B 0x69 84 (P 0x675142) D)) (B 0x559a88654b 84 (P 0x67514842) (B 0 60 (B 0x5a 44 (P 0x3f36) (B 0 51 (B 0x69 77 (P 0x746157) (P 0x46453d)) (B 0x69 59 (P 0x8e4f4e) (P 0x574e45)))) D)))))))
theorem ct_m30_32_96_12 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 87 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_12 = true := by rfl
def t_m30_32_96_13 : CertTree := (B 0x662f2b2a 87 (B 0x4d413c383431 81 (P 0x3d) (B 0x4b 35 (P 0x2d) (B 0 47 (P 0x3d36) (B 0 51 (P 0x473e) (B 0 60 (P 0x575047) (B 0x8c696250 84 (P 0x5f5142) D)))))) (B 0x3c 84 (B 0x895f4d34a3a19c938c59 44 (P 0x4c40) (P 0x3f)) (B 0 60 (B 0x694d41 44 (P 0x4742403f34333130) (B 0x4b31 51 (P 0x47403e38) (B 0x5c47 77 (P 0x575251) (B 0x686252 81 (B 0x454236 35 (P 0x5727) (P 0x4827)) (P 0x484536))))) D)))
theorem ct_m30_32_96_13 : checkOneKTree (-30) (98) 32 96 0x1809324021808900900000000 0x1000000000000000100000000 0xc325820a4c908864224800 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_96_13 = true := by rfl
def hp1Cert_m30_32_96 : List CertTree := [t_m30_32_96_0,t_m30_32_96_1,t_m30_32_96_2,t_m30_32_96_3,t_m30_32_96_4,t_m30_32_96_5,t_m30_32_96_6,t_m30_32_96_7,t_m30_32_96_8,t_m30_32_96_9,t_m30_32_96_10,t_m30_32_96_11,t_m30_32_96_12,t_m30_32_96_13]

theorem checkHp1_m30_32_96 : checkKAll (-30) (98) 32 96 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 96)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 96)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 96)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_96 = true := by
  have hPc : (Nat.land 0x304841809324021808900900000000 (rangeMask 32 96)) = 0x1809324021808900900000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 96)) = 0x1000000000000000100000000 := by rfl
  have hRem : (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 96)) (-30))))) = 0xc325820a4c908864224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m30_32_96
  refine checkKAll_of_dirs (cs1 := [t_m30_32_96_6,t_m30_32_96_7,t_m30_32_96_8,t_m30_32_96_9,t_m30_32_96_10,t_m30_32_96_11,t_m30_32_96_12,t_m30_32_96_13]) (aBits := [35,44,47,51,59,60]) (bBits := [65,74,77,80,81,84,87,95]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m30_32_96_0 ?_; refine checkKDirList_cons_tree ct_m30_32_96_1 ?_; refine checkKDirList_cons_tree ct_m30_32_96_2 ?_; refine checkKDirList_cons_tree ct_m30_32_96_3 ?_; refine checkKDirList_cons_tree ct_m30_32_96_4 ?_; refine checkKDirList_cons_tree ct_m30_32_96_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m30_32_96_6 ?_; refine checkKDirList_cons_tree ct_m30_32_96_7 ?_; refine checkKDirList_cons_tree ct_m30_32_96_8 ?_; refine checkKDirList_cons_tree ct_m30_32_96_9 ?_; refine checkKDirList_cons_tree ct_m30_32_96_10 ?_; refine checkKDirList_cons_tree ct_m30_32_96_11 ?_; refine checkKDirList_cons_tree ct_m30_32_96_12 ?_; refine checkKDirList_cons_tree ct_m30_32_96_13 ?_; rfl

def t_m30_32_102_0 : CertTree := (B 0x423f3a39 96 (B 0x8c86524b 44 (P 0x57513d) (B 0x3d 59 (P 0x604f) (P 0x5a4f))) (P 0x4f484637))
theorem ct_m30_32_102_0 : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 35 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_102_0 = true := by rfl
private abbrev v_m30_32_102_1 := verifyTree (-30) (104) 32 102 12 false (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_1l : CertTree := (P 0x53514a3d)
theorem ct_m30_32_102_1l : v_m30_32_102_1 25 0x40000020000000100100000000 0x40009320021808900100000000 0x8004060a4c808860020000 0x8004000000000060020000 [(0x4000000000040000000,0),(0x8000000000000020020000,0)] t_m30_32_102_1l = true := by rfl
def t_m30_32_102_1rl : CertTree := (P 0x48)
theorem ct_m30_32_102_1rl : v_m30_32_102_1 24 0x40000000000000900100000000 0x40009300021808900100000000 0x8000060a4c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rl = true := by rfl
def t_m30_32_102_1rrl : CertTree := (P 0x48)
theorem ct_m30_32_102_1rrl : v_m30_32_102_1 23 0x40008000000000100100000000 0x40009300021808100100000000 0x8000060a4c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrl = true := by rfl
def t_m30_32_102_1rrrl : CertTree := (P 0x37)
theorem ct_m30_32_102_1rrrl : v_m30_32_102_1 22 0x40000000000008100100000000 0x40001300021808100100000000 0x8000060a0c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrl = true := by rfl
def t_m30_32_102_1rrrrl : CertTree := (P 0x48)
theorem ct_m30_32_102_1rrrrl : v_m30_32_102_1 21 0x40000000000800100100000000 0x40001300021800100100000000 0x8000060a0c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrrl = true := by rfl
def t_m30_32_102_1rrrrrl : CertTree := (B 0x6865564e40 65 (P 0x4948) (P 0x5a))
theorem ct_m30_32_102_1rrrrrl : v_m30_32_102_1 20 0x40000000001000100100000000 0x40001300021000100100000000 0x8000060a0c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrrrl = true := by rfl
def t_m30_32_102_1rrrrrrl : CertTree := (P 0x36)
theorem ct_m30_32_102_1rrrrrrl : v_m30_32_102_1 19 0x40001000000000100100000000 0x40001300020000100100000000 0x8000060004000020020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrrrrl = true := by rfl
def t_m30_32_102_1rrrrrrr : CertTree := (B 0 65 (B 0x49 80 D (B 0 81 (K 0x39) (K 0x39))) (B 0x49 80 (B 0x3a 81 (K 0x39) (K 0x39)) (B 0x3a 81 (K 0x39) (K 0x39))))
theorem ct_m30_32_102_1rrrrrrr : v_m30_32_102_1 19 0x40000000000000100100000000 0x40000300020000100100000000 0x8000060004000020020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrrrrr = true := by rfl
def t_m30_32_102_1rrrrrr : CertTree := (B 0x8c8864604e40 84 t_m30_32_102_1rrrrrrl t_m30_32_102_1rrrrrrr)
theorem ct_m30_32_102_1rrrrrr : v_m30_32_102_1 20 0x40000000000000100100000000 0x40001300020000100100000000 0x8000060a0c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000100100000000) (Pc1 := 0x40001300020000100100000000) (rem1 := 0x8000060a0c808820020000) (m1 := 0x8000000000000020020000) (c1 := [(0x8000000000000020020000,0)]) (r2 := 0x8000060004000020020000) (m2 := 0x8000000000000020020000) (c2 := [(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1rrrrrrl ct_m30_32_102_1rrrrrrr
def t_m30_32_102_1rrrrr : CertTree := (B 0 60 t_m30_32_102_1rrrrrl t_m30_32_102_1rrrrrr)
theorem ct_m30_32_102_1rrrrr : v_m30_32_102_1 21 0x40000000000000100100000000 0x40001300021000100100000000 0x8000060a0c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000100100000000) (Pc1 := 0x40001300021000100100000000) (rem1 := 0x8000060a0c808820020000) (m1 := 0x8000000000000020020000) (c1 := [(0x8000000000000020020000,0)]) (r2 := 0x8000060a0c808820020000) (m2 := 0x8000000000000020020000) (c2 := [(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1rrrrrl ct_m30_32_102_1rrrrrr
def t_m30_32_102_1rrrr : CertTree := (B 0 59 t_m30_32_102_1rrrrl t_m30_32_102_1rrrrr)
theorem ct_m30_32_102_1rrrr : v_m30_32_102_1 22 0x40000000000000100100000000 0x40001300021800100100000000 0x8000060a0c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000100100000000) (Pc1 := 0x40001300021800100100000000) (rem1 := 0x8000060a0c808820020000) (m1 := 0x8000000000000020020000) (c1 := [(0x8000000000000020020000,0)]) (r2 := 0x8000060a0c808820020000) (m2 := 0x8000000000000020020000) (c2 := [(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1rrrrl ct_m30_32_102_1rrrrr
def t_m30_32_102_1rrr : CertTree := (B 0x51 51 t_m30_32_102_1rrrl t_m30_32_102_1rrrr)
theorem ct_m30_32_102_1rrr : v_m30_32_102_1 23 0x40000000000000100100000000 0x40001300021808100100000000 0x8000060a4c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000100100000000) (Pc1 := 0x40001300021808100100000000) (rem1 := 0x8000060a4c808820020000) (m1 := 0x8000000000000020020000) (c1 := [(0x8000000000000020020000,0)]) (r2 := 0x8000060a0c808820020000) (m2 := 0x8000000000000020020000) (c2 := [(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1rrrl ct_m30_32_102_1rrrr
def t_m30_32_102_1rr : CertTree := (B 0 87 t_m30_32_102_1rrl t_m30_32_102_1rrr)
theorem ct_m30_32_102_1rr : v_m30_32_102_1 24 0x40000000000000100100000000 0x40009300021808100100000000 0x8000060a4c808820020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1rr = true :=
  verifyTree_B (Pr1 := 0x40000000000000100100000000) (Pc1 := 0x40009300021808100100000000) (rem1 := 0x8000060a4c808820020000) (m1 := 0x8000000000000020020000) (c1 := [(0x8000000000000020020000,0)]) (r2 := 0x8000060a4c808820020000) (m2 := 0x8000000000000020020000) (c2 := [(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1rrl ct_m30_32_102_1rrr
def t_m30_32_102_1r : CertTree := (B 0x3d 47 t_m30_32_102_1rl t_m30_32_102_1rr)
theorem ct_m30_32_102_1r : v_m30_32_102_1 25 0x40000000000000100100000000 0x40009300021808900100000000 0x8004060a4c808860020000 0x8004000000000060020000 [(0x4000000000040000000,0),(0x8000000000000020020000,0)] t_m30_32_102_1r = true :=
  verifyTree_B (Pr1 := 0x40000000000000100100000000) (Pc1 := 0x40009300021808900100000000) (rem1 := 0x8004060a4c808860020000) (m1 := 0x8004000000000060020000) (c1 := [(0x4000000000040000000,0),(0x8000000000000020020000,0)]) (r2 := 0x8000060a4c808820020000) (m2 := 0x8000000000000020020000) (c2 := [(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1rl ct_m30_32_102_1rr
def t_m30_32_102_1 : CertTree := (B 0x3431 77 t_m30_32_102_1l t_m30_32_102_1r)
theorem ct_m30_32_102_1 : v_m30_32_102_1 26 0x40000000000000100100000000 0x40009320021808900100000000 0x8004860a4c808860020000 0x8000000000000020020000 [(0x8000000000000020020000,0)] t_m30_32_102_1 = true :=
  verifyTree_B (Pr1 := 0x40000000000000100100000000) (Pc1 := 0x40009320021808900100000000) (rem1 := 0x8004860a4c808860020000) (m1 := 0x8000000000000020020000) (c1 := [(0x8000000000000020020000,0)]) (r2 := 0x8004060a4c808860020000) (m2 := 0x8004000000000060020000) (c2 := [(0x4000000000040000000,0),(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1l ct_m30_32_102_1r
theorem ct_m30_32_102_1_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 44 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_102_1 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000000100100000000) (Pc2 := 0x40009320021808900100000000) (r2 := 0xc324860a4c808864220000) (m2 := 0) (c2 := []) (r3 := 0x8004860a4c808860020000) (m3 := 0x8000000000000020020000) (c3 := [(0x8000000000000020020000,0)]) rfl rfl rfl ct_m30_32_102_1
def t_m30_32_102_2 : CertTree := (P 0x4e49484542)
theorem ct_m30_32_102_2 : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 47 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_102_2 = true := by rfl
private abbrev v_m30_32_102_3 := verifyTree (-30) (104) 32 102 27 false (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_3 : CertTree := (B 0x605d554c4642 47 D (B 0 60 (P 0x6965) (B 0 74 D (B 0 65 (K 0x45) (K 0x45)))))
theorem ct_m30_32_102_3 : v_m30_32_102_3 26 0x40000000000800000100000000 0x40008004021800800100000000 0x800402024c908040020000 0x8004020000108040020000 [(0x8000000000100000020000,0),(0x20000008000000000,0),(0x4000000000040000000,0)] t_m30_32_102_3 = true := by rfl
theorem ct_m30_32_102_3_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 59 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_102_3 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000800000100000000) (Pc2 := 0x40008004021800800100000000) (r2 := 0xc32486024c908844220000) (m2 := 0) (c2 := []) (r3 := 0x800402024c908040020000) (m3 := 0x8004020000108040020000) (c3 := [(0x8000000000100000020000,0),(0x20000008000000000,0),(0x4000000000040000000,0)]) rfl rfl rfl ct_m30_32_102_3
def t_m30_32_102_4 : CertTree := (P 0x5c564642)
theorem ct_m30_32_102_4 : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 60 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_102_4 = true := by rfl
private abbrev v_m30_32_102_5 := verifyTree (-30) (104) 32 102 33 false (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_5 : CertTree := (B 0x66635246 47 D (B 0 60 (P 0x61) (K 0)))
theorem ct_m30_32_102_5 : v_m30_32_102_5 26 0x40000000020000000100000000 0x40008004021000800100000000 0x800400024c800040020000 0x8004000200800040020000 [(0x200800000000000,0),(0x4000000000040000000,0),(0x8000000000000000020000,0)] t_m30_32_102_5 = true := by rfl
theorem ct_m30_32_102_5_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 65 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_102_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000020000000100000000) (Pc2 := 0x40008004021000800100000000) (r2 := 0xc324840a4c908064220000) (m2 := 0) (c2 := []) (r3 := 0x800400024c800040020000) (m3 := 0x8004000200800040020000) (c3 := [(0x200800000000000,0),(0x4000000000040000000,0),(0x8000000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_5
private abbrev v_m30_32_102_6 := verifyTree (-30) (104) 32 102 28 true (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_6 : CertTree := (B 0x655e564642 47 D (B 0 65 (K 0x45) (K 0x45)))
theorem ct_m30_32_102_6 : v_m30_32_102_6 26 0x40000004000000000100000000 0x40008004020000800100000000 0x8000020a4c808000020000 0x8000020800008000020000 [(0x8000000800000000020000,0),(0x20000008000000000,0)] t_m30_32_102_6 = true := by rfl
theorem ct_m30_32_102_6_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 74 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_102_6 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000004000000000100000000) (Pc2 := 0x40008004020000800100000000) (r2 := 0xc320860a4c808864220000) (m2 := 0) (c2 := []) (r3 := 0x8000020a4c808000020000) (m3 := 0x8000020800008000020000) (c3 := [(0x8000000800000000020000,0),(0x20000008000000000,0)]) rfl rfl rfl ct_m30_32_102_6
private abbrev v_m30_32_102_7 := verifyTree (-30) (104) 32 102 22 true (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_7 : CertTree := (B 0x625f50474642 47 D (B 0 60 (P 0x56) (B 0 65 D (B 0 77 (P 0x3d) (B 0 59 (B 0x3f 74 D (K 0)) (B 0x3f 74 (K 0x40) (K 0x40)))))))
theorem ct_m30_32_102_7 : v_m30_32_102_7 26 0x40000100000000000100000000 0x40008124021800800100000000 0x8004020a48908040020000 0x8004000000000040020000 [(0x4000000000040000000,0),(0x8000000000000000020000,0)] t_m30_32_102_7 = true := by rfl
theorem ct_m30_32_102_7_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 80 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_102_7 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000100000000000100000000) (Pc2 := 0x40008124021800800100000000) (r2 := 0xc224860a48908864220000) (m2 := 0) (c2 := []) (r3 := 0x8004020a48908040020000) (m3 := 0x8004000000000040020000) (c3 := [(0x4000000000040000000,0),(0x8000000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_7
private abbrev v_m30_32_102_8 := verifyTree (-30) (104) 32 102 21 true (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_8l : CertTree := D
theorem ct_m30_32_102_8l : v_m30_32_102_8 25 0x40000200000000800100000000 0x40008324021800800100000000 0x8000060844108000020000 0x8000040000000000020000 [(0x8000040000000000020000,0)] t_m30_32_102_8l = true := by rfl
def t_m30_32_102_8r : CertTree := (B 0 77 (P 0x3d) (B 0x5e 59 (B 0x4f3f 74 D (B 0 60 (P 0x40) (B 0 65 (B 0x45 80 D (K 0)) (B 0x45 80 (K 0x3a) (K 0x3a))))) (B 0x4f3f 60 (P 0x55) (B 0 65 (B 0x45 80 D (B 0 74 (K 0x40) (K 0x40))) (B 0x45 74 (B 0x40 80 (K 0x3a) (K 0x3a)) (B 0x40 80 (K 0x3a) (K 0x3a)))))))
theorem ct_m30_32_102_8r : v_m30_32_102_8 25 0x40000200000000000100000000 0x40008324021800000100000000 0x8000060844108000020000 0x8000040000000000020000 [(0x8000040000000000020000,0)] t_m30_32_102_8r = true := by rfl
def t_m30_32_102_8 : CertTree := (B 0x574642 47 t_m30_32_102_8l t_m30_32_102_8r)
theorem ct_m30_32_102_8 : v_m30_32_102_8 26 0x40000200000000000100000000 0x40008324021800800100000000 0x8004060a44908040020000 0x8004040000000040020000 [(0x8000040000000000020000,0),(0x4000000000040000000,0)] t_m30_32_102_8 = true :=
  verifyTree_B (Pr1 := 0x40000200000000000100000000) (Pc1 := 0x40008324021800800100000000) (rem1 := 0x8004060a44908040020000) (m1 := 0x8004040000000040020000) (c1 := [(0x8000040000000000020000,0),(0x4000000000040000000,0)]) (r2 := 0x8000060844108000020000) (m2 := 0x8000040000000000020000) (c2 := [(0x8000040000000000020000,0)]) rfl rfl rfl ct_m30_32_102_8l ct_m30_32_102_8r
theorem ct_m30_32_102_8_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 81 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_102_8 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000200000000000100000000) (Pc2 := 0x40008324021800800100000000) (r2 := 0xc124860a44908864220000) (m2 := 0) (c2 := []) (r3 := 0x8004060a44908040020000) (m3 := 0x8004040000000040020000) (c3 := [(0x8000040000000000020000,0),(0x4000000000040000000,0)]) rfl rfl rfl ct_m30_32_102_8
def t_m30_32_102_9 : CertTree := (B 0x464342 47 D (P 0x48))
theorem ct_m30_32_102_9 : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 84 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_102_9 = true := by rfl
def t_m30_32_102_10 : CertTree := (P 0x4e49484542)
theorem ct_m30_32_102_10 : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 87 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_102_10 = true := by rfl
private abbrev v_m30_32_102_11 := verifyTree (-30) (104) 32 102 7 true (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_11l : CertTree := (P 0x3e39)
theorem ct_m30_32_102_11l : v_m30_32_102_11 25 0x40800000000008000100000000 0x40809324001808900100000000 0x8100040a04900820020000 0x8100000000000000020000 [(0x8100000000000000020000,0)] t_m30_32_102_11l = true := by rfl
def t_m30_32_102_11r : CertTree := (B 0x53 84 (P 0x5f4236) (B 0x4236 77 (P 0x3d) (B 0x49 47 D (B 0 60 (P 0x47) (B 0 80 D (B 0 87 D (B 0 44 (B 0x4030 59 D (B 0 81 (K 0x39) (K 0x39))) (B 0x30 59 (B 0x3f 74 D (B 0 81 (K 0x39) (K 0x39))) (B 0x3f 74 (B 0x40 81 (K 0x39) (K 0x39)) (B 0x40 81 (K 0x39) (K 0x39)))))))))))
theorem ct_m30_32_102_11r : v_m30_32_102_11 25 0x40800000000000000100000000 0x40809324001800900100000000 0x8100040a04900820020000 0x8100000000000000020000 [(0x8100000000000000020000,0)] t_m30_32_102_11r = true := by rfl
def t_m30_32_102_11 : CertTree := (B 0x504d413834312e2d 51 t_m30_32_102_11l t_m30_32_102_11r)
theorem ct_m30_32_102_11 : v_m30_32_102_11 26 0x40800000000000000100000000 0x40809324001808900100000000 0x8124840a4c908864020000 0x8100000000000000020000 [(0x8100000000000000020000,0)] t_m30_32_102_11 = true :=
  verifyTree_B (Pr1 := 0x40800000000000000100000000) (Pc1 := 0x40809324001808900100000000) (rem1 := 0x8124840a4c908864020000) (m1 := 0x8100000000000000020000) (c1 := [(0x8100000000000000020000,0)]) (r2 := 0x8100040a04900820020000) (m2 := 0x8100000000000000020000) (c2 := [(0x8100000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_11l ct_m30_32_102_11r
theorem ct_m30_32_102_11_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_102_11 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40800000000000000100000000) (Pc2 := 0x40809324001808900100000000) (r2 := 0xc324840a4c908864220000) (m2 := 0) (c2 := []) (r3 := 0x8124840a4c908864020000) (m3 := 0x8100000000000000020000) (c3 := [(0x8100000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_11
private abbrev v_m30_32_102_12 := verifyTree (-30) (104) 32 102 6 true (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_102_12l : CertTree := (P 0x4e4b4542)
theorem ct_m30_32_102_12l : v_m30_32_102_12 25 0x41000000000000800100000000 0x41809324021808900100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12l = true := by rfl
def t_m30_32_102_12rl : CertTree := (P 0x4e4b4542)
theorem ct_m30_32_102_12rl : v_m30_32_102_12 24 0x41000200000000000100000000 0x41809324021808100100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rl = true := by rfl
def t_m30_32_102_12rrl : CertTree := (P 0x494542)
theorem ct_m30_32_102_12rrl : v_m30_32_102_12 23 0x41008000000000000100000000 0x41809124021808100100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrl = true := by rfl
def t_m30_32_102_12rrrll : CertTree := (P 0x3e)
theorem ct_m30_32_102_12rrrll : v_m30_32_102_12 21 0x41800000000008000100000000 0x41801124001808100100000000 0x8300000800100020020000 0x8300000000000000020000 [(0x8300000000000000020000,0)] t_m30_32_102_12rrrll = true := by rfl
def t_m30_32_102_12rrrlr : CertTree := (B 0 60 (P 0x47) (B 0 77 (P 0x3d) (B 0 80 D (B 0 84 (P 0x585142) (B 0 44 (B 0x4030 59 D (K 0)) (B 0x30 59 (B 0x3f 74 D (K 0)) (B 0x3f 74 (K 0x40) (K 0x40))))))))
theorem ct_m30_32_102_12rrrlr : v_m30_32_102_12 21 0x41800000000000000100000000 0x41801124001800100100000000 0x8300000800100020020000 0x8300000000000000020000 [(0x8300000000000000020000,0)] t_m30_32_102_12rrrlr = true := by rfl
def t_m30_32_102_12rrrl : CertTree := (B 0x52504d4b41382b 51 t_m30_32_102_12rrrll t_m30_32_102_12rrrlr)
theorem ct_m30_32_102_12rrrl : v_m30_32_102_12 22 0x41800000000000000100000000 0x41801124021808100100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrrl = true :=
  verifyTree_B (Pr1 := 0x41800000000000000100000000) (Pc1 := 0x41801124001808100100000000) (rem1 := 0x8304000a4c908060020000) (m1 := 0x8204000008800040020000) (c1 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) (r2 := 0x8300000800100020020000) (m2 := 0x8300000000000000020000) (c2 := [(0x8300000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12rrrll ct_m30_32_102_12rrrlr
def t_m30_32_102_12rrrrl : CertTree := (P 0x4d4b454437)
theorem ct_m30_32_102_12rrrrl : v_m30_32_102_12 21 0x41000000000008000100000000 0x41001124021808100100000000 0x8204020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrrrl = true := by rfl
def t_m30_32_102_12rrrrrl : CertTree := (P 0x4e4b453d)
theorem ct_m30_32_102_12rrrrrl : v_m30_32_102_12 20 0x41000020000000000100000000 0x41001124021800100100000000 0x820002084c908020020000 0x8200000008800000020000 [(0x8800000000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrrrrl = true := by rfl
def t_m30_32_102_12rrrrrr : CertTree := (B 0 59 (B 0x4f423f 60 (P 0x6965) (B 0x65 44 D (B 0 74 D (B 0 84 (P 0x36) (B 0 65 (B 0x45 80 D (K 0)) (B 0x45 80 (K 0x3a) (K 0x3a))))))) (B 0x4f3f 65 (B 0x675f45 60 (P 0x655c) (B 0 80 D (B 0 84 (P 0x5742) (B 0 44 (K 0x4030) (B 0x30 74 (K 0x40) (K 0x40)))))) (B 0x45 44 (B 0x30 84 (P 0x464236) (B 0x604c42 60 (P 0x40) (B 0 80 (K 0x3a) (K 0x3a)))) (B 0x4230 60 (P 0x4e46) (B 0 84 (P 0x4c36) (B 0 74 (B 0x564e 80 (K 0x3a) (K 0x3a)) (B 0x4e40 80 (K 0x3a) (K 0x3a))))))))
theorem ct_m30_32_102_12rrrrrr : v_m30_32_102_12 20 0x41000000000000000100000000 0x41001104021800100100000000 0x820002084c908020020000 0x8200000008800000020000 [(0x8800000000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrrrrr = true := by rfl
def t_m30_32_102_12rrrrr : CertTree := (B 0x5237 77 t_m30_32_102_12rrrrrl t_m30_32_102_12rrrrrr)
theorem ct_m30_32_102_12rrrrr : v_m30_32_102_12 21 0x41000000000000000100000000 0x41001124021800100100000000 0x8204020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrrrr = true :=
  verifyTree_B (Pr1 := 0x41000000000000000100000000) (Pc1 := 0x41001124021800100100000000) (rem1 := 0x8204020a4c908060020000) (m1 := 0x8204000008800040020000) (c1 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) (r2 := 0x820002084c908020020000) (m2 := 0x8200000008800000020000) (c2 := [(0x8800000000000,0),(0x8200000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12rrrrrl ct_m30_32_102_12rrrrrr
def t_m30_32_102_12rrrr : CertTree := (B 0x2b 51 t_m30_32_102_12rrrrl t_m30_32_102_12rrrrr)
theorem ct_m30_32_102_12rrrr : v_m30_32_102_12 22 0x41000000000000000100000000 0x41001124021808100100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrrr = true :=
  verifyTree_B (Pr1 := 0x41000000000000000100000000) (Pc1 := 0x41001124021808100100000000) (rem1 := 0x8304020a4c908060020000) (m1 := 0x8204000008800040020000) (c1 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) (r2 := 0x8204020a4c908060020000) (m2 := 0x8204000008800040020000) (c2 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12rrrrl ct_m30_32_102_12rrrrr
def t_m30_32_102_12rrr : CertTree := (B 0 95 t_m30_32_102_12rrrl t_m30_32_102_12rrrr)
theorem ct_m30_32_102_12rrr : v_m30_32_102_12 23 0x41000000000000000100000000 0x41801124021808100100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rrr = true :=
  verifyTree_B (Pr1 := 0x41000000000000000100000000) (Pc1 := 0x41801124021808100100000000) (rem1 := 0x8304020a4c908060020000) (m1 := 0x8204000008800040020000) (c1 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) (r2 := 0x8304020a4c908060020000) (m2 := 0x8204000008800040020000) (c2 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12rrrl ct_m30_32_102_12rrrr
def t_m30_32_102_12rr : CertTree := (B 0 87 t_m30_32_102_12rrl t_m30_32_102_12rrr)
theorem ct_m30_32_102_12rr : v_m30_32_102_12 24 0x41000000000000000100000000 0x41809124021808100100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12rr = true :=
  verifyTree_B (Pr1 := 0x41000000000000000100000000) (Pc1 := 0x41809124021808100100000000) (rem1 := 0x8304020a4c908060020000) (m1 := 0x8204000008800040020000) (c1 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) (r2 := 0x8304020a4c908060020000) (m2 := 0x8204000008800040020000) (c2 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12rrl ct_m30_32_102_12rrr
def t_m30_32_102_12r : CertTree := (B 0 81 t_m30_32_102_12rl t_m30_32_102_12rr)
theorem ct_m30_32_102_12r : v_m30_32_102_12 25 0x41000000000000000100000000 0x41809324021808100100000000 0x8304020a4c908060020000 0x8204000008800040020000 [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)] t_m30_32_102_12r = true :=
  verifyTree_B (Pr1 := 0x41000000000000000100000000) (Pc1 := 0x41809324021808100100000000) (rem1 := 0x8304020a4c908060020000) (m1 := 0x8204000008800040020000) (c1 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) (r2 := 0x8304020a4c908060020000) (m2 := 0x8204000008800040020000) (c2 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12rl ct_m30_32_102_12rr
def t_m30_32_102_12 : CertTree := (B 0x483c34312e2d 47 t_m30_32_102_12l t_m30_32_102_12r)
theorem ct_m30_32_102_12 : v_m30_32_102_12 26 0x41000000000000000100000000 0x41809324021808900100000000 0x8324820a4c908864020000 0x8200000000000000020000 [(0x8200000000000000020000,0)] t_m30_32_102_12 = true :=
  verifyTree_B (Pr1 := 0x41000000000000000100000000) (Pc1 := 0x41809324021808900100000000) (rem1 := 0x8324820a4c908864020000) (m1 := 0x8200000000000000020000) (c1 := [(0x8200000000000000020000,0)]) (r2 := 0x8304020a4c908060020000) (m2 := 0x8204000008800040020000) (c2 := [(0x8800000000000,0),(0x4000000000040000000,0),(0x8200000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12l ct_m30_32_102_12r
theorem ct_m30_32_102_12_k : checkOneKTree (-30) (104) 32 102 0x41809324021808900900000000 0x40000000000000000100000000 0xc324860a4c908864220000 96 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_102_12 = true :=
  checkOneKTree_of_verify (Pr2 := 0x41000000000000000100000000) (Pc2 := 0x41809324021808900100000000) (r2 := 0xc324820a4c908864220000) (m2 := 0) (c2 := []) (r3 := 0x8324820a4c908864020000) (m3 := 0x8200000000000000020000) (c3 := [(0x8200000000000000020000,0)]) rfl rfl rfl ct_m30_32_102_12
def hp1Cert_m30_32_102 : List CertTree := [t_m30_32_102_0,t_m30_32_102_1,t_m30_32_102_2,t_m30_32_102_3,t_m30_32_102_4,t_m30_32_102_5,t_m30_32_102_6,t_m30_32_102_7,t_m30_32_102_8,t_m30_32_102_9,t_m30_32_102_10,t_m30_32_102_11,t_m30_32_102_12]

theorem checkHp1_m30_32_102 : checkKAll (-30) (104) 32 102 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 102)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_102 = true := by
  have hPc : (Nat.land 0x304841809324021808900900000000 (rangeMask 32 102)) = 0x41809324021808900900000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) = 0x40000000000000000100000000 := by rfl
  have hRem : (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (-30))))) = 0xc324860a4c908864220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m30_32_102
  refine checkKAll_of_dirs (cs1 := [t_m30_32_102_6,t_m30_32_102_7,t_m30_32_102_8,t_m30_32_102_9,t_m30_32_102_10,t_m30_32_102_11,t_m30_32_102_12]) (aBits := [35,44,47,51,59,60,65]) (bBits := [74,77,80,81,84,87,95,96]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m30_32_102_0 ?_; refine checkKDirList_cons_tree ct_m30_32_102_1_k ?_; refine checkKDirList_cons_tree ct_m30_32_102_2 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m30_32_102_3_k ?_; refine checkKDirList_cons_tree ct_m30_32_102_4 ?_; refine checkKDirList_cons_tree ct_m30_32_102_5_k ?_; rfl
  · refine checkKDirList_cons_tree ct_m30_32_102_6_k ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m30_32_102_7_k ?_; refine checkKDirList_cons_tree ct_m30_32_102_8_k ?_; refine checkKDirList_cons_tree ct_m30_32_102_9 ?_; refine checkKDirList_cons_tree ct_m30_32_102_10 ?_; refine checkKDirList_cons_tree ct_m30_32_102_11_k ?_; refine checkKDirList_cons_tree ct_m30_32_102_12_k ?_; rfl

def t_m30_32_107_0 : CertTree := (B 0x444135312e2c252322 51 (P 0x4c4743402f) (B 0x5f5247 60 (P 0x38) (B 0x56 81 (P 0x4d39) (B 0x6539 95 D (B 0x34 74 (P 0x499794615e4328) (B 0x61403d 44 D (P 0x644328)))))))
theorem ct_m30_32_107_0 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 35 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_107_0 = true := by rfl
def t_m30_32_107_1 : CertTree := (B 0x47413d373534312c 51 (P 0x6453494432) (B 0x44 47 D (B 0 59 (P 0x6440) (B 0 60 (P 0x4d403b) (B 0 84 (P 0x484036) D)))))
theorem ct_m30_32_107_1 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 44 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_107_1 = true := by rfl
def t_m30_32_107_2 : CertTree := (B 0x41393534312c 60 (P 0x878567564738) (B 0x675647 84 (P 0x4233) D))
theorem ct_m30_32_107_2 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 47 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_107_2 = true := by rfl
def t_m30_32_107_3 : CertTree := (P 0x696253)
theorem ct_m30_32_107_3 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 51 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_107_3 = true := by rfl
def t_m30_32_107_4 : CertTree := (B 0x444241 60 (P 0x3b) D)
theorem ct_m30_32_107_4 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 59 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_107_4 = true := by rfl
def t_m30_32_107_5 : CertTree := (B 0x444241 60 (P 0x3b) D)
theorem ct_m30_32_107_5 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 80 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_107_5 = true := by rfl
def t_m30_32_107_6 : CertTree := (B 0x574b4442 60 (P 0x3b) D)
theorem ct_m30_32_107_6 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 81 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_107_6 = true := by rfl
def t_m30_32_107_7 : CertTree := (P 0x7e66605f514842413534)
theorem ct_m30_32_107_7 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 84 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_107_7 = true := by rfl
def t_m30_32_107_8 : CertTree := (B 0x44413534 60 (P 0x3b) (B 0x9768 84 (P 0x36) D))
theorem ct_m30_32_107_8 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 87 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_107_8 = true := by rfl
def t_m30_32_107_9 : CertTree := (B 0x413d373534312c 47 D (B 0x42 51 (P 0x49444032) (B 0x44 60 (P 0x49403b) (B 0 84 (P 0x484036) D))))
theorem ct_m30_32_107_9 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_107_9 = true := by rfl
def t_m30_32_107_10 : CertTree := (B 0x524844413c3534312c 47 D (B 0 51 (P 0x32) (B 0 60 (P 0x3b) (B 0 84 (P 0x535142) D))))
theorem ct_m30_32_107_10 : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 96 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_107_10 = true := by rfl
private abbrev v_m30_32_107_11 := verifyTree (-30) (109) 32 107 5 true (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_107_11l : CertTree := (P 0x32)
theorem ct_m30_32_107_11l : v_m30_32_107_11 25 0x840000000000008000100000000 0x841809304021808900100000000 0x108304060a44900820020000 0x108004000000000800020000 [(0x4000000000800000000,0),(0x108000000000000000020000,0)] t_m30_32_107_11l = true := by rfl
def t_m30_32_107_11rl : CertTree := (P 0x3b)
theorem ct_m30_32_107_11rl : v_m30_32_107_11 24 0x840000000001000000100000000 0x841809304021800900100000000 0x108304060a04900820020000 0x108004000000000800020000 [(0x4000000000800000000,0),(0x108000000000000000020000,0)] t_m30_32_107_11rl = true := by rfl
def t_m30_32_107_11rrl : CertTree := D
theorem ct_m30_32_107_11rrl : v_m30_32_107_11 23 0x840008000000000000100000000 0x841809304020800900100000000 0x108304060804900820020000 0x108004000000000800020000 [(0x4000000000800000000,0),(0x108000000000000000020000,0)] t_m30_32_107_11rrl = true := by rfl
def t_m30_32_107_11rrrl : CertTree := D
theorem ct_m30_32_107_11rrrl : v_m30_32_107_11 22 0x840000000000000800100000000 0x841801304020800900100000000 0x108300060804100020020000 0x108000000000000000020000 [(0x108000000000000000020000,0)] t_m30_32_107_11rrrl = true := by rfl
def t_m30_32_107_11rrrr : CertTree := (B 0 84 (P 0x535142) (B 0 44 (B 0x4e30 59 D (B 0 65 (B 0x402b 80 D (B 0 81 (B 0x39 96 D (K 0)) (B 0x39 96 (K 0x2a) (K 0x2a)))) (B 0x40 80 (B 0x3a 95 D (B 0 81 (B 0x39 96 D (K 0)) (B 0x39 96 (K 0x2a) (K 0x2a)))) (B 0x3a 81 (B 0x39 96 D (B 0 95 (K 0x2b) (K 0x2b))) (B 0x39 95 (B 0x2b 96 (K 0x2a) (K 0x2a)) (B 0x2b 96 (K 0x2a) (K 0x2a))))))) (B 0x30 95 (B 0x4c2b 80 D (B 0 59 (B 0x3a 74 D (B 0 81 (B 0x39 96 D (K 0)) (B 0x39 96 (K 0x2a) (K 0x2a)))) (B 0x3a 81 (B 0x39 96 D (B 0 74 (K 0x40) (K 0x40))) (B 0x39 74 (B 0x40 96 (K 0x2a) (K 0x2a)) (B 0x40 96 (K 0x2a) (K 0x2a)))))) (B 0x2b 59 (B 0x3f 74 D (B 0 65 (B 0x40 80 D (B 0 81 (B 0x39 96 D (K 0)) (B 0x39 96 (K 0x2a) (K 0x2a)))) (B 0x40 81 (B 0x39 96 D (B 0 80 (K 0x3a) (K 0x3a))) (B 0x39 80 (B 0x3a 96 (K 0x2a) (K 0x2a)) (B 0x3a 96 (K 0x2a) (K 0x2a)))))) (B 0x3f 65 (B 0x45 80 D (B 0 81 (B 0x39 96 D (B 0 74 (K 0x40) (K 0x40))) (B 0x39 74 (B 0x40 96 (K 0x2a) (K 0x2a)) (B 0x40 96 (K 0x2a) (K 0x2a))))) (B 0x45 81 (B 0x39 96 D (B 0 74 (B 0x40 80 (K 0x3a) (K 0x3a)) (B 0x40 80 (K 0x3a) (K 0x3a)))) (B 0x39 74 (B 0x40 80 (B 0x3a 96 (K 0x2a) (K 0x2a)) (B 0x3a 96 (K 0x2a) (K 0x2a))) (B 0x40 80 (B 0x3a 96 (K 0x2a) (K 0x2a)) (B 0x3a 96 (K 0x2a) (K 0x2a))))))))))
theorem ct_m30_32_107_11rrrr : v_m30_32_107_11 22 0x840000000000000000100000000 0x841801304020800100100000000 0x108300060804100020020000 0x108000000000000000020000 [(0x108000000000000000020000,0)] t_m30_32_107_11rrrr = true := by rfl
def t_m30_32_107_11rrr : CertTree := (B 0x975d 47 t_m30_32_107_11rrrl t_m30_32_107_11rrrr)
theorem ct_m30_32_107_11rrr : v_m30_32_107_11 23 0x840000000000000000100000000 0x841801304020800900100000000 0x108304060804900820020000 0x108004000000000800020000 [(0x4000000000800000000,0),(0x108000000000000000020000,0)] t_m30_32_107_11rrr = true :=
  verifyTree_B (Pr1 := 0x840000000000000000100000000) (Pc1 := 0x841801304020800900100000000) (rem1 := 0x108304060804900820020000) (m1 := 0x108004000000000800020000) (c1 := [(0x4000000000800000000,0),(0x108000000000000000020000,0)]) (r2 := 0x108300060804100020020000) (m2 := 0x108000000000000000020000) (c2 := [(0x108000000000000000020000,0)]) rfl rfl rfl ct_m30_32_107_11rrrl ct_m30_32_107_11rrrr
def t_m30_32_107_11rr : CertTree := (B 0x47 87 t_m30_32_107_11rrl t_m30_32_107_11rrr)
theorem ct_m30_32_107_11rr : v_m30_32_107_11 24 0x840000000000000000100000000 0x841809304020800900100000000 0x108304060a04900820020000 0x108004000000000800020000 [(0x4000000000800000000,0),(0x108000000000000000020000,0)] t_m30_32_107_11rr = true :=
  verifyTree_B (Pr1 := 0x840000000000000000100000000) (Pc1 := 0x841809304020800900100000000) (rem1 := 0x108304060a04900820020000) (m1 := 0x108004000000000800020000) (c1 := [(0x4000000000800000000,0),(0x108000000000000000020000,0)]) (r2 := 0x108304060804900820020000) (m2 := 0x108004000000000800020000) (c2 := [(0x4000000000800000000,0),(0x108000000000000000020000,0)]) rfl rfl rfl ct_m30_32_107_11rrl ct_m30_32_107_11rrr
def t_m30_32_107_11r : CertTree := (B 0x44 60 t_m30_32_107_11rl t_m30_32_107_11rr)
theorem ct_m30_32_107_11r : v_m30_32_107_11 25 0x840000000000000000100000000 0x841809304021800900100000000 0x108304060a44900820020000 0x108004000000000800020000 [(0x4000000000800000000,0),(0x108000000000000000020000,0)] t_m30_32_107_11r = true :=
  verifyTree_B (Pr1 := 0x840000000000000000100000000) (Pc1 := 0x841809304021800900100000000) (rem1 := 0x108304060a44900820020000) (m1 := 0x108004000000000800020000) (c1 := [(0x4000000000800000000,0),(0x108000000000000000020000,0)]) (r2 := 0x108304060a04900820020000) (m2 := 0x108004000000000800020000) (c2 := [(0x4000000000800000000,0),(0x108000000000000000020000,0)]) rfl rfl rfl ct_m30_32_107_11rl ct_m30_32_107_11rr
def t_m30_32_107_11 : CertTree := (B 0x413534312c2825 51 t_m30_32_107_11l t_m30_32_107_11r)
theorem ct_m30_32_107_11 : v_m30_32_107_11 26 0x840000000000000000100000000 0x841809304021808900100000000 0x10c304860a4c908864020000 0x108000000000000000020000 [(0x108000000000000000020000,0)] t_m30_32_107_11 = true :=
  verifyTree_B (Pr1 := 0x840000000000000000100000000) (Pc1 := 0x841809304021808900100000000) (rem1 := 0x10c304860a4c908864020000) (m1 := 0x108000000000000000020000) (c1 := [(0x108000000000000000020000,0)]) (r2 := 0x108304060a44900820020000) (m2 := 0x108004000000000800020000) (c2 := [(0x4000000000800000000,0),(0x108000000000000000020000,0)]) rfl rfl rfl ct_m30_32_107_11l ct_m30_32_107_11r
theorem ct_m30_32_107_11_k : checkOneKTree (-30) (109) 32 107 0x841809324021808900900000000 0x800000000000000000100000000 0x90c305860a4c908864224000 102 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_107_11 = true :=
  checkOneKTree_of_verify (Pr2 := 0x840000000000000000100000000) (Pc2 := 0x841809304021808900100000000) (r2 := 0x90c304860a4c908864224000) (m2 := 0) (c2 := []) (r3 := 0x10c304860a4c908864020000) (m3 := 0x108000000000000000020000) (c3 := [(0x108000000000000000020000,0)]) rfl rfl rfl ct_m30_32_107_11
def hp1Cert_m30_32_107 : List CertTree := [t_m30_32_107_0,t_m30_32_107_1,t_m30_32_107_2,t_m30_32_107_3,t_m30_32_107_4,t_m30_32_107_5,t_m30_32_107_6,t_m30_32_107_7,t_m30_32_107_8,t_m30_32_107_9,t_m30_32_107_10,t_m30_32_107_11]

theorem checkHp1_m30_32_107 : checkKAll (-30) (109) 32 107 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 107)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_107 = true := by
  have hPc : (Nat.land 0x304841809324021808900900000000 (rangeMask 32 107)) = 0x841809324021808900900000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) = 0x800000000000000000100000000 := by rfl
  have hRem : (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 107)) (-30))))) = 0x90c305860a4c908864224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m30_32_107
  refine checkKAll_of_dirs (cs1 := [t_m30_32_107_5,t_m30_32_107_6,t_m30_32_107_7,t_m30_32_107_8,t_m30_32_107_9,t_m30_32_107_10,t_m30_32_107_11]) (aBits := [35,44,47,51,59,60,65]) (bBits := [74,77,80,81,84,87,95,96,102]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m30_32_107_0 ?_; refine checkKDirList_cons_tree ct_m30_32_107_1 ?_; refine checkKDirList_cons_tree ct_m30_32_107_2 ?_; refine checkKDirList_cons_tree ct_m30_32_107_3 ?_; refine checkKDirList_cons_tree ct_m30_32_107_4 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m30_32_107_5 ?_; refine checkKDirList_cons_tree ct_m30_32_107_6 ?_; refine checkKDirList_cons_tree ct_m30_32_107_7 ?_; refine checkKDirList_cons_tree ct_m30_32_107_8 ?_; refine checkKDirList_cons_tree ct_m30_32_107_9 ?_; refine checkKDirList_cons_tree ct_m30_32_107_10 ?_; refine checkKDirList_cons_tree ct_m30_32_107_11_k ?_; rfl

def t_m30_32_110_0 : CertTree := (B 0x3e3a39322e2a292220 51 (P 0x4d44414038) (B 0x5344 96 (P 0x48414033) (B 0x48 59 (P 0x4f) (B 0 77 (P 0x8e825843) (B 0x52 44 (P 0x5549464331) (B 0x403d31 47 (P 0x5e43) (B 0 74 (B 0x4f 60 (P 0x41) (B 0 81 (P 0x56) (B 0 84 (P 0x57) (B 0 102 (P 0x2d) D)))) (P 0x5e4f))))))))
theorem ct_m30_32_110_0 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 35 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_110_0 = true := by rfl
def t_m30_32_110_1 : CertTree := (B 0x3e29252420 51 (P 0x5f554d46424138322f2e23) (B 0x32 35 (P 0x61564991524746443d3a312d) (B 0x28 60 (P 0x4d4a44413938312e2c) (B 0 84 (B 0xa08e5944 59 (P 0x5855423f36) (P 0x6260504e)) D))))
theorem ct_m30_32_110_1 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 44 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_110_1 = true := by rfl
def t_m30_32_110_2 : CertTree := (B 0x3e393329252420 35 (P 0x4644433d3a37) (B 0x513728 84 (P 0x58a66657483f2a) (B 0x2a 60 (P 0x4a46433d3a2c) D)))
theorem ct_m30_32_110_2 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 47 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_110_2 = true := by rfl
def t_m30_32_110_3 : CertTree := (P 0x694d42)
theorem ct_m30_32_110_3 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 51 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_110_3 = true := by rfl
def t_m30_32_110_4 : CertTree := (B 0x8f5d3e 60 (P 0x38) D)
theorem ct_m30_32_110_4 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 59 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_110_4 = true := by rfl
def t_m30_32_110_5 : CertTree := (B 0x4a 35 (P 0x4744) (P 0x4544))
theorem ct_m30_32_110_5 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 60 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_110_5 = true := by rfl
def t_m30_32_110_6 : CertTree := (B 0x443f3e3633322e 47 (P 0x535148403d39) (P 0x786660514839))
theorem ct_m30_32_110_6 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 84 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_110_6 = true := by rfl
def t_m30_32_110_7 : CertTree := (B 0x453e 60 (P 0x38) (B 0x41 84 (B 0x68513f 35 (P 0x50433d3c3a) (P 0x36)) D))
theorem ct_m30_32_110_7 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 87 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_110_7 = true := by rfl
def t_m30_32_110_8 : CertTree := (B 0x3e39332e29252420 35 (P 0x4644433d3a37) (B 0x3728 51 (P 0x4c4241403823) (B 0x5532 59 (P 0x4c4241403d3a2b) (B 0x78676440 77 D (P 0x4f4c3d)))))
theorem ct_m30_32_110_8 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_110_8 = true := by rfl
def t_m30_32_110_9 : CertTree := (B 0x3e322e 35 (P 0x362d) (B 0x443a31 81 (P 0x534b37) (B 0x5a 47 (P 0x4237) (B 0 95 (P 0x64544b3d3734) (B 0x34 51 (P 0x38372f) (B 0 60 (P 0x534a413d38) (B 0x6f6641 84 (P 0x36) D)))))))
theorem ct_m30_32_110_9 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 96 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_110_9 = true := by rfl
private abbrev v_m30_32_110_10 := verifyTree (-30) (112) 32 110 8 true (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_32_110_10l : CertTree := (P 0x4427)
theorem ct_m30_32_110_10l : v_m30_32_110_10 25 0x4040000000000000000900000000 0x4841809224021808900900000000 0x80c224860a44900824020000 0x80c020000000000804020000 [(0x20000000000800000000,0),(0x4000000000000004000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10l = true := by rfl
def t_m30_32_110_10rl : CertTree := (P 0x2f)
theorem ct_m30_32_110_10rl : v_m30_32_110_10 24 0x4040000000000008000100000000 0x4041809224021808900100000000 0x808220060844900820020000 0x808020000000000800020000 [(0x20000000000800000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10rl = true := by rfl
def t_m30_32_110_10rrl : CertTree := (P 0x5042)
theorem ct_m30_32_110_10rrl : v_m30_32_110_10 23 0x4040001000000000000100000000 0x4041809224021800900100000000 0x808220060804900820020000 0x808020000000000800020000 [(0x20000000000800000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10rrl = true := by rfl
def t_m30_32_110_10rrrl : CertTree := (P 0x38)
theorem ct_m30_32_110_10rrrl : v_m30_32_110_10 22 0x4040000000001000000100000000 0x4041808224021800900100000000 0x808220060804100820020000 0x808020000000000800020000 [(0x20000000000800000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10rrrl = true := by rfl
def t_m30_32_110_10rrrr : CertTree := (B 0x9a60 47 D (B 0 77 (P 0x51) (B 0 87 D (B 0 95 D (B 0 44 (B 0x4028 59 D (B 0 81 (B 0x39 96 D (B 0 65 (K 0x3d) (K 0x3d))) (B 0x39 65 (B 0x3d 96 (K 0x2a) (K 0x2a)) (B 0x3d 96 (K 0x2a) (K 0x2a))))) (B 0x28 59 (B 0x37 74 D (B 0 81 (B 0x39 96 D (B 0 65 (K 0x3d) (K 0x3d))) (B 0x39 65 (B 0x3d 96 (K 0x2a) (K 0x2a)) (B 0x3d 96 (K 0x2a) (K 0x2a))))) (B 0x37 81 (B 0x39 96 D (B 0 65 (B 0x3d 74 (K 0x40) (K 0x40)) (B 0x3d 74 (K 0x40) (K 0x40)))) (B 0x39 65 (B 0x3d 74 (B 0x40 96 (K 0x2a) (K 0x2a)) (B 0x40 96 (K 0x2a) (K 0x2a))) (B 0x3d 74 (B 0x40 96 (K 0x2a) (K 0x2a)) (B 0x40 96 (K 0x2a) (K 0x2a)))))))))))
theorem ct_m30_32_110_10rrrr : v_m30_32_110_10 22 0x4040000000000000000100000000 0x4041808224020800900100000000 0x808220060804100820020000 0x808020000000000800020000 [(0x20000000000800000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10rrrr = true := by rfl
def t_m30_32_110_10rrr : CertTree := (B 0x42 60 t_m30_32_110_10rrrl t_m30_32_110_10rrrr)
theorem ct_m30_32_110_10rrr : v_m30_32_110_10 23 0x4040000000000000000100000000 0x4041808224021800900100000000 0x808220060804900820020000 0x808020000000000800020000 [(0x20000000000800000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10rrr = true :=
  verifyTree_B (Pr1 := 0x4040000000000000000100000000) (Pc1 := 0x4041808224021800900100000000) (rem1 := 0x808220060804900820020000) (m1 := 0x808020000000000800020000) (c1 := [(0x20000000000800000000,0),(0x808000000000000000020000,0)]) (r2 := 0x808220060804100820020000) (m2 := 0x808020000000000800020000) (c2 := [(0x20000000000800000000,0),(0x808000000000000000020000,0)]) rfl rfl rfl ct_m30_32_110_10rrrl ct_m30_32_110_10rrrr
def t_m30_32_110_10rr : CertTree := (B 0x41 84 t_m30_32_110_10rrl t_m30_32_110_10rrr)
theorem ct_m30_32_110_10rr : v_m30_32_110_10 24 0x4040000000000000000100000000 0x4041809224021800900100000000 0x808220060844900820020000 0x808020000000000800020000 [(0x20000000000800000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10rr = true :=
  verifyTree_B (Pr1 := 0x4040000000000000000100000000) (Pc1 := 0x4041809224021800900100000000) (rem1 := 0x808220060844900820020000) (m1 := 0x808020000000000800020000) (c1 := [(0x20000000000800000000,0),(0x808000000000000000020000,0)]) (r2 := 0x808220060804900820020000) (m2 := 0x808020000000000800020000) (c2 := [(0x20000000000800000000,0),(0x808000000000000000020000,0)]) rfl rfl rfl ct_m30_32_110_10rrl ct_m30_32_110_10rrr
def t_m30_32_110_10r : CertTree := (B 0x4434312d 51 t_m30_32_110_10rl t_m30_32_110_10rr)
theorem ct_m30_32_110_10r : v_m30_32_110_10 25 0x4040000000000000000100000000 0x4841809224021808900100000000 0x80c224860a44900824020000 0x80c020000000000804020000 [(0x20000000000800000000,0),(0x4000000000000004000000,0),(0x808000000000000000020000,0)] t_m30_32_110_10r = true :=
  verifyTree_B (Pr1 := 0x4040000000000000000100000000) (Pc1 := 0x4041809224021808900100000000) (rem1 := 0x80c224860a44900824020000) (m1 := 0x80c020000000000804020000) (c1 := [(0x20000000000800000000,0),(0x4000000000000004000000,0),(0x808000000000000000020000,0)]) (r2 := 0x808220060844900820020000) (m2 := 0x808020000000000800020000) (c2 := [(0x20000000000800000000,0),(0x808000000000000000020000,0)]) rfl rfl rfl ct_m30_32_110_10rl ct_m30_32_110_10rr
def t_m30_32_110_10 : CertTree := (B 0x3e322e2925 35 t_m30_32_110_10l t_m30_32_110_10r)
theorem ct_m30_32_110_10 : v_m30_32_110_10 26 0x4040000000000000000100000000 0x4841809224021808900900000000 0x80c224860a4c908864020000 0x808000000000000000020000 [(0x808000000000000000020000,0)] t_m30_32_110_10 = true :=
  verifyTree_B (Pr1 := 0x4040000000000000000100000000) (Pc1 := 0x4841809224021808900900000000) (rem1 := 0x80c224860a4c908864020000) (m1 := 0x808000000000000000020000) (c1 := [(0x808000000000000000020000,0)]) (r2 := 0x80c224860a44900824020000) (m2 := 0x80c020000000000804020000) (c2 := [(0x20000000000800000000,0),(0x4000000000000004000000,0),(0x808000000000000000020000,0)]) rfl rfl rfl ct_m30_32_110_10l ct_m30_32_110_10r
theorem ct_m30_32_110_10_k : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 102 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_110_10 = true :=
  checkOneKTree_of_verify (Pr2 := 0x4040000000000000000100000000) (Pc2 := 0x4841809224021808900900000000) (r2 := 0xa0190c224860a4c908864224820) (m2 := 0) (c2 := []) (r3 := 0x80c224860a4c908864020000) (m3 := 0x808000000000000000020000) (c3 := [(0x808000000000000000020000,0)]) rfl rfl rfl ct_m30_32_110_10
def t_m30_32_110_11 : CertTree := (B 0x3e35292520 51 (P 0x4d444140382f) (B 0x4744 47 (P 0x2b2a) (B 0x2e 95 (P 0x2b2a) (B 0x34 60 (P 0x4f49413938) (B 0 44 (B 0x4c46ac312b 59 D (B 0x3a 84 (P 0x42) (B 0 102 (B 0x24 87 D (B 0 81 (B 0x39 96 D (B 0 65 (K 0x3d) (K 0x3d))) (B 0x39 65 (B 0x3d 96 (K 0x2a) (K 0x2a)) (B 0x3d 96 (K 0x2a) (K 0x2a))))) D))) (B 0x4c312b28 84 (P 0x464036) (B 0 102 (B 0x4224 87 D (B 0 59 (B 0x37 74 D (B 0 81 (B 0x39 96 D (B 0 65 (K 0x3d) (K 0x3d))) (B 0x39 65 (B 0x3d 96 (K 0x2a) (K 0x2a)) (B 0x3d 96 (K 0x2a) (K 0x2a))))) (B 0x37 81 (B 0x39 96 D (B 0 65 (B 0x3d 74 (K 0x40) (K 0x40)) (B 0x3d 74 (K 0x40) (K 0x40)))) (B 0x39 65 (B 0x3d 74 (B 0x40 96 (K 0x2a) (K 0x2a)) (B 0x40 96 (K 0x2a) (K 0x2a))) (B 0x3d 74 (B 0x40 96 (K 0x2a) (K 0x2a)) (B 0x40 96 (K 0x2a) (K 0x2a))))))) D)))))))
theorem ct_m30_32_110_11 : checkOneKTree (-30) (112) 32 110 0x4841809324021808900900000000 0x4000000000000000000100000000 0xa0190c225860a4c908864224820 107 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_110_11 = true := by rfl
def hp1Cert_m30_32_110 : List CertTree := [t_m30_32_110_0,t_m30_32_110_1,t_m30_32_110_2,t_m30_32_110_3,t_m30_32_110_4,t_m30_32_110_5,t_m30_32_110_6,t_m30_32_110_7,t_m30_32_110_8,t_m30_32_110_9,t_m30_32_110_10,t_m30_32_110_11]

theorem checkHp1_m30_32_110 : checkKAll (-30) (112) 32 110 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 110)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_110 = true := by
  have hPc : (Nat.land 0x304841809324021808900900000000 (rangeMask 32 110)) = 0x4841809324021808900900000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) = 0x4000000000000000000100000000 := by rfl
  have hRem : (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (-30))))) = 0xa0190c225860a4c908864224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m30_32_110
  refine checkKAll_of_dirs (cs1 := [t_m30_32_110_6,t_m30_32_110_7,t_m30_32_110_8,t_m30_32_110_9,t_m30_32_110_10,t_m30_32_110_11]) (aBits := [35,44,47,51,59,60,65]) (bBits := [74,77,80,81,84,87,95,96,102,107]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m30_32_110_0 ?_; refine checkKDirList_cons_tree ct_m30_32_110_1 ?_; refine checkKDirList_cons_tree ct_m30_32_110_2 ?_; refine checkKDirList_cons_tree ct_m30_32_110_3 ?_; refine checkKDirList_cons_tree ct_m30_32_110_4 ?_; refine checkKDirList_cons_tree ct_m30_32_110_5 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m30_32_110_6 ?_; refine checkKDirList_cons_tree ct_m30_32_110_7 ?_; refine checkKDirList_cons_tree ct_m30_32_110_8 ?_; refine checkKDirList_cons_tree ct_m30_32_110_9 ?_; refine checkKDirList_cons_tree ct_m30_32_110_10_k ?_; refine checkKDirList_cons_tree ct_m30_32_110_11 ?_; rfl

def t_m30_32_116_0 : CertTree := (B 0x221b1a 102 (P 0x423f3e3b39382d2c2a24231e) (B 0 44 (B 0x3938312c2a2423 51 (P 0x473e3b32) (B 0x3e 110 (P 0x52463b3a25) (B 0x8752 107 (P 0x3d3b3a28) (B 0x403d2b 47 (P 0x554c4948) (P 0x2e))))) (B 0 107 (B 0x3938312c2b2a2423 110 (P 0x583d9d523e3b) (P 0x52433e3d3b3a3728)) (B 0 110 (B 0x9d523e3d3b3a39382524231916 47 (P 0x40) (P 0x5543)) (B 0x392a1c16 87 (P 0x514e3d3c2d) (B 0 51 (P 0x5f5d52423e3b363223) (B 0x4da3523e3823 84 (B 0x3fada9a8666230 47 D (P 0x5443)) (B 0 60 (B 0x8c7d685c4a473b2c 81 (P 0x42) (P 0x45)) D))))))))
theorem ct_m30_32_116_0 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 35 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_116_0 = true := by rfl
def t_m30_32_116_1 : CertTree := (B 0x392a2822 51 (P 0x32312f23) (B 0x3e23 65 (P 0x55524d40383734312c) (B 0x5231 84 (P 0x4d40a89d9c95664430) (B 0x3f30 96 (P 0x332c24) (B 0 87 (P 0xa75d513c) (B 0x51 102 (P 0x2d2c1e) (B 0x54 60 (B 0x6856473b2c 77 (P 0x531f) (B 0 81 D (B 0 95 D (B 0 59 (B 0x614f37 47 (B 0 80 D (X 0 LeafCert.inExtraK0)) (P 0x1f)) (B 0x6137 47 (P 0x1f) (B 0 80 (X 0x4c34 LeafCert.inExtraK0) (X 0x4c34 LeafCert.inExtraK0))))))) D)))))))
theorem ct_m30_32_116_1 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 44 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_116_1 = true := by rfl
def t_m30_32_116_2 : CertTree := (B 0x993d392e2a2822 60 (P 0x48382c) (B 0x482c 84 (P 0x30) D))
theorem ct_m30_32_116_2 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 47 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_116_2 = true := by rfl
def t_m30_32_116_3 : CertTree := (B 0x8e62423e3b3933322e2a28 60 D (P 0x5d532c))
theorem ct_m30_32_116_3 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 51 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_116_3 = true := by rfl
def t_m30_32_116_4 : CertTree := (B 0x453e39382e 60 (P 0x48463b2c) (B 0x4d2c 84 (P 0x3f30) D))
theorem ct_m30_32_116_4 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 59 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_116_4 = true := by rfl
def t_m30_32_116_5 : CertTree := (P 0x4846453e3b39382e)
theorem ct_m30_32_116_5 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 60 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_32_116_5 = true := by rfl
def t_m30_32_116_6 : CertTree := (B 0x453e393837 77 (B 0x6746 59 (P 0x3a) (P 0x58)) (P 0x4c46))
theorem ct_m30_32_116_6 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_116_6 = true := by rfl
def t_m30_32_116_7 : CertTree := (B 0x5a4b3e382e2a28 65 (P 0x43a38f6652) (B 0x4531 81 (P 0x4da1995742) (B 0x33 60 (B 0x5c57483b2c 84 (P 0x30) (P 0x604c)) (P 0x504d483b2c))))
theorem ct_m30_32_116_7 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 96 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_116_7 = true := by rfl
def t_m30_32_116_8 : CertTree := (B 0x39382c2a 51 (P 0x443e3b32) (B 0x443e 60 (P 0x4d3b) (B 0x4d 47 (P 0x402e) (B 0 65 D (B 0 74 (P 0x312b) (B 0 81 (P 0x585750) (B 0 84 (P 0x6553) (B 0 102 (P 0x3f2d) D))))))))
theorem ct_m30_32_116_8 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 107 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_116_8 = true := by rfl
def t_m30_32_116_9 : CertTree := (B 0x3e29221b1a 51 (P 0x47443b3923) (B 0x32 60 (P 0x504d3b39382c) (B 0x3b38 47 (P 0x5e39) (B 0x2e 81 (P 0x65624139) (B 0x4d39 65 (P 0x4946433425) (B 0 107 (P 0x5852) (B 0x311f 74 (P 0x4c4640281c) (B 0x52 84 (P 0x4944) (B 0 102 (P 0x3f3a1e) D)))))))))
theorem ct_m30_32_116_9 : checkOneKTree (-30) (118) 32 116 0x104841809324021808900900000000 0x100000000000000000000100000000 0xa01908325860a4c908864224800 110 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_32_116_9 = true := by rfl
def hp1Cert_m30_32_116 : List CertTree := [t_m30_32_116_0,t_m30_32_116_1,t_m30_32_116_2,t_m30_32_116_3,t_m30_32_116_4,t_m30_32_116_5,t_m30_32_116_6,t_m30_32_116_7,t_m30_32_116_8,t_m30_32_116_9]

theorem checkHp1_m30_32_116 : checkKAll (-30) (118) 32 116 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 116)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_116 = true := by
  have hPc : (Nat.land 0x304841809324021808900900000000 (rangeMask 32 116)) = 0x104841809324021808900900000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) = 0x100000000000000000000100000000 := by rfl
  have hRem : (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (-30))))) = 0xa01908325860a4c908864224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m30_32_116
  refine checkKAll_of_dirs (cs1 := [t_m30_32_116_6,t_m30_32_116_7,t_m30_32_116_8,t_m30_32_116_9]) (aBits := [35,44,47,51,59,60,65]) (bBits := [77,80,81,84,87,95,96,102,107,110]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m30_32_116_0 ?_; refine checkKDirList_cons_tree ct_m30_32_116_1 ?_; refine checkKDirList_cons_tree ct_m30_32_116_2 ?_; refine checkKDirList_cons_tree ct_m30_32_116_3 ?_; refine checkKDirList_cons_tree ct_m30_32_116_4 ?_; refine checkKDirList_cons_tree ct_m30_32_116_5 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m30_32_116_6 ?_; refine checkKDirList_cons_tree ct_m30_32_116_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m30_32_116_8 ?_; refine checkKDirList_cons_tree ct_m30_32_116_9 ?_; rfl

def hp1Cert_m30_32_117 : List CertTree :=
[(B 0x221b 102 (P 0x4e4b4845423f39363433313024) (B 0x30 47 (P 0x43423f3936343331) (B 0x21 44 (P 0x4b484543423f393736343331) (B 0x34311e 96 (P 0x4e4b45423f37363327) (B 0x482a 51 (P 0x5f5a453e392f25) (B 0x25 95 (P 0x6245423f3937363328) (B 0x512b 110 (P 0x45423f3a39372019) (B 0x19 107 (P 0x5d56494745413f351f1c) (B 0x491f1c 60 (P 0x472e) (B 0x8f4b2e 59 (P 0x2d) (B 0x4f4c 80 (P 0x37) (P 0x6442)))))))))))),(B 0x51453f3d39 96 (B 0x40 47 D (B 0 51 D (B 0 59 D (B 0 60 (P 0x47) (B 0 65 (B 0 77 D (B 0 80 D (B 0 81 D (B 0 84 (B 0 102 D (K 0)) (P 0x4c))))) (P 0x61)))))) (P 0x4840)),(B 0x3f393431302b2a22 81 (P 0x454325) (B 0x9a4543 60 (P 0x4a2e) (B 0x492e 84 (P 0x585748) D))),(P 0x3831302b2a),(P 0x4a48474039343130),(P 0x8075676648403934),(P 0x403f),(P 0x48454039),(P 0x434039),(P 0x8067665f48403934),(B 0x403431302b2a 77 (P 0x9a5a49453f) (B 0x9a3f 60 (P 0x4a2e) (B 0x4f2e 74 (B 0x628b777668 47 (P 0x58) (P 0x58)) (P 0x3c)))),(B 0x4e393431302b2a22 77 (B 0 95 (P 0x413d28) (B 0x9a6753 51 (P 0x3825) (B 0x25 74 D (P 0x623d)))) (P 0x45423f)),(B 0x39352a221f 51 (P 0x4644402f25) (B 0x44413125 44 (P 0x403f) (B 0x341e 60 (P 0x473f2e) (B 0x5647 102 (B 0x5d4e3f30 81 (P 0x43) (P 0x62)) (P 0x5d4f4e3f30))))),(P 0x45444140201f1b),(B 0x3e3b3938 51 (P 0x47) (P 0x4d))]

theorem checkHp1_m30_32_117 : checkKAll (-30) (119) 32 117 (Nat.land 0x304841809324021808900900000000 (rangeMask 32 117)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 117)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_32_117 = true := by rfl

def hp0Cert_m30_32 : List (List CertTree) := [hp1Cert_m30_32_60,hp1Cert_m30_32_65,hp1Cert_m30_32_74,hp1Cert_m30_32_77,hp1Cert_m30_32_80,hp1Cert_m30_32_81,hp1Cert_m30_32_84,hp1Cert_m30_32_87,hp1Cert_m30_32_95,hp1Cert_m30_32_96,hp1Cert_m30_32_102,hp1Cert_m30_32_107,hp1Cert_m30_32_110,hp1Cert_m30_32_116,hp1Cert_m30_32_117]

theorem checkHp0_m30_32 : checkHp0Cert (-30) 0x304841809324021808900900000000 32 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [35,44,47,51,59,60,65,74,77,80,81,84,87,95,96,102,107,110,116,117] hp0Cert_m30_32 = true := by
  unfold hp0Cert_m30_32
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_32_117 ?_
  rfl

def hp1Cert_m30_35_60 : List CertTree :=
[(P 0x58),(B 0x655d53524f4e 47 (B 0x58 44 D (B 0 51 D (X 0 LeafCert.inExtraK0))) (P 0x5857))]

theorem checkHp1_m30_35_60 : checkKAll (-30) (65) 35 60 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 60)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_60 = true := by rfl

def hp1Cert_m30_35_74 : List CertTree :=
[(B 0x68624f454443 60 (P 0x4b3f) D),(P 0x57564f)]

theorem checkHp1_m30_35_74 : checkKAll (-30) (79) 35 74 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 74)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 74)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_74 = true := by rfl

def hp1Cert_m30_35_77 : List CertTree :=
[(B 0x6762534c4b4a4543413d3c 59 (P 0x61554f4940) (P 0x554f494640)),(P 0x504e4c4b),(P 0x977367625f534a46454341403c)]

theorem checkHp1_m30_35_77 : checkKAll (-30) (82) 35 77 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 77)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_77 = true := by rfl

def hp1Cert_m30_35_80 : List CertTree :=
[(B 0x504b474645433e 47 (P 0x40) (P 0x615f4f)),(B 0x685249484645 59 (P 0x4c) (P 0x584f)),(P 0x5453524948),(B 0x685752504d4b 59 D (K 0)),(B 0x624846453e 60 (P 0x57504b) D),(B 0x5f524a45433e3c 60 (P 0x5c5a5756504e4b48) D)]

theorem checkHp1_m30_35_80 : checkKAll (-30) (85) 35 80 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 80)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_80 = true := by rfl

def hp1Cert_m30_35_81 : List CertTree :=
[(P 0x6058514f4e4c48),(B 0x635a5452514948464543 59 (P 0x4c) (P 0x58)),(P 0x54),(P 0x61857e7d694846454443),(P 0x5a5352),(B 0x69625f524847453e3c39 59 (P 0x4c) (P 0x65))]

theorem checkHp1_m30_35_81 : checkKAll (-30) (86) 35 81 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 81)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_81 = true := by rfl

def hp1Cert_m30_35_84 : List CertTree :=
[(B 0x916c6961544b453d3c3a363431 47 (P 0x33) (B 0x4c42 51 (P 0x46) (P 0x6455))),(B 0x9168525145423d3c3a3634 51 (P 0x4737) (B 0x37 59 (B 0x63 60 (P 0x574c4b3f) (P 0x403f)) (P 0x64588863))),(P 0x47464543423d3c),(P 0x40),(P 0x40),(B 0x6261453c3a36 47 (P 0x4e4d423d33) (P 0x544b43423d33)),(B 0x885f53524b4a454342413d3c363433 44 (P 0x6e673f) (P 0x7d603f)),(P 0x3e3c),(P 0x5451)]

theorem checkHp1_m30_35_84 : checkKAll (-30) (89) 35 84 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 84)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_84 = true := by rfl

def hp1Cert_m30_35_87 : List CertTree :=
[(B 0x694b403f3c 60 (P 0x5a564f43) D),(B 0x5d4e4b48 60 (P 0x55) D),(P 0x5c4f4e4d4c4342403f),(P 0x51),(P 0x564f4b),(P 0x69676662534e4b434241403f3c),(B 0x524b3e3c 51 (P 0x535044) (P 0x6883695f47)),(B 0x5a4e423f 60 (P 0x5552) D),(B 0x3c31 44 (P 0x61514b40) (B 0x3f 81 (P 0x454240) (B 0x3633 47 (P 0x454240) (B 0x42 59 (P 0x4543) (B 0x9166654c4945 60 (P 0x48) (P 0x7669684f4e4b))))))]

theorem checkHp1_m30_35_87 : checkKAll (-30) (92) 35 87 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 87)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_87 = true := by rfl

def hp1Cert_m30_35_95 : List CertTree :=
[(B 0x685251483c3a 60 (B 0x4d4b41 59 (B 0x4e 80 (P 0x4337) (B 0x7c6437 51 D (B 0 74 D (B 0 81 D (X 0 LeafCert.inExtraK0))))) (P 0x4f40)) D),(P 0x54494847464544433c),(K 0x65504d4b4948464543),(B 0x5f5352484645433c 59 (P 0x40) (P 0x58)),(B 0x4845433c 60 (B 0x685d55504d4b41 51 D (B 0 59 D (B 0 74 D (B 0 77 (P 0x3a) (K 0))))) D),(B 0x5754484543423c38 60 (P 0x504b41) D),(B 0x5d4e4b41 51 (P 0x44) (P 0x5c))]

theorem checkHp1_m30_35_95 : checkKAll (-30) (100) 35 95 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 95)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_95 = true := by rfl

def hp1Cert_m30_35_96 : List CertTree :=
[(P 0x696254514b4845403f39),(B 0x685251483a3934 74 (P 0x8662615e5d3d) (B 0x613d 81 (P 0x36) (B 0x42 59 (P 0x3f) (B 0x8863584f 60 (P 0x4b) D)))),(B 0x625f48474539 60 D (P 0x64635a57544b)),(B 0x696564614f48474543 47 (P 0x58) (P 0x4c)),(P 0x7a625e5d484544),(B 0x48474539 47 (P 0x686662585743) (P 0x80625f5c5743)),(B 0x4839 47 (P 0x66655754514b4342) (B 0x5743 60 (B 0x5a8f524b47 74 (P 0x5d40) (P 0x3d)) D)),(B 0x66483934 77 (P 0x4a45413a) (B 0x6852513a 81 (P 0x4542) (B 0x4236 59 (B 0x63 60 (B 0x4b40 44 D (B 0 51 (P 0x5c) (B 0 74 (P 0x3d) (B 0 80 D (X 0 (LeafCert.neitherK0 [(14,[(-58,1),(-45,1)])])))))) (P 0x574c4b)) (P 0x3f)))),(P 0x69605d54514b4845403f39),(B 0x6648392f2e2d2a 77 (P 0x49413a34) (B 0x52 44 (P 0x414038) (B 0 74 (P 0x615e4d4c4b49413d) (B 0 87 (P 0x3f38) (B 0x49 81 (P 0x56464538) (B 0x36 84 (P 0x80746159) (B 0 47 (B 0x856863614d46423433 59 (P 0x3f) (B 0x58 51 (P 0x38) (B 0 80 D (B 0 60 (X 0 LeafCert.inExtraK0) D)))) (P 0x6362616057534d433433))))))))]

theorem checkHp1_m30_35_96 : checkKAll (-30) (101) 35 96 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 96)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 96)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_96 = true := by rfl

def t_m30_35_102_0 : CertTree := (B 0x28221f 47 (P 0x5d5a5754514e4b48453c3634332a21) (B 0 51 (P 0x413e3a33312e25) (B 0 80 (B 0xa39a97914e4b473e342b 60 (P 0x4d40) (P 0x5c5a40)) (B 0x4b34 60 (B 0x9a86685c56504a4731 77 (P 0x4037) (P 0x372e)) (B 0x4e 81 (B 0x61575540a39a635f5a563d332e2a 59 (P 0x36) (P 0x5e49)) (B 0xa391695a 87 (B 0x7f629a8c82635c513c3324 59 (P 0x402d) (P 0x4f)) (B 0x6463553d3c3324 84 (P 0x85615e59544c42) (P 0x7d67614f423a3027))))))))
theorem ct_m30_35_102_0 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 44 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_102_0 = true := by rfl
def t_m30_35_102_1 : CertTree := (B 0x392822 80 (P 0x47453f3e3c2b) (B 0x34 51 (P 0x413f25) (B 0 60 (P 0x47412e) (B 0x4b2e 87 (P 0x5a57544e48453f3c3724) (B 0x685d835237 74 (P 0x64a4856561564e3d3c3a31) (B 0x61544e3d3c3a31 59 (P 0x402d) (P 0x645e2d)))))))
theorem ct_m30_35_102_1 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 47 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_102_1 = true := by rfl
def t_m30_35_102_2 : CertTree := (P 0x4d4c4842413e3d3c3331)
theorem ct_m30_35_102_2 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 51 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_102_2 = true := by rfl
def t_m30_35_102_3 : CertTree := (P 0x534c4b4842403d3a37363433)
theorem ct_m30_35_102_3 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 59 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_102_3 = true := by rfl
def t_m30_35_102_4 : CertTree := (P 0x504c4b4847464342413f3d37343330)
theorem ct_m30_35_102_4 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 60 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_102_4 = true := by rfl
def t_m30_35_102_5 : CertTree := (P 0x5856544d4c4b494443423d3c3a33)
theorem ct_m30_35_102_5 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 74 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_5 = true := by rfl
def t_m30_35_102_6 : CertTree := (P 0x5a5553524c4b4a484643413f3d37343330)
theorem ct_m30_35_102_6 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 77 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_6 = true := by rfl
def t_m30_35_102_7 : CertTree := (P 0x5c5a574e4b4743423f3e3d3c)
theorem ct_m30_35_102_7 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 80 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_7 = true := by rfl
def t_m30_35_102_8 : CertTree := (B 0x5a57544643423f3d3c 80 (P 0x4b34) (B 0x34 59 (P 0x36) (B 0x49 74 (P 0x3a) (B 0x45 60 (P 0x5d50) (B 0 77 (X 0x37 LeafCert.inExtraK0) (P 0x4837))))))
theorem ct_m30_35_102_8 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 81 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_8 = true := by rfl
def t_m30_35_102_9 : CertTree := (B 0x9782593028 80 (P 0x544b4743423f3c34312b) (B 0x7574624b34 59 (P 0x645e5d584f4c3a3733) (P 0x5442989586582d)))
theorem ct_m30_35_102_9 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 84 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_9 = true := by rfl
def t_m30_35_102_10 : CertTree := (B 0x28 51 (P 0x4d4c4842403e3d3c33312e25) (B 0 84 (P 0x9594898882686059514e3c31302e27) (B 0x685130 80 (P 0x4e4b4843403f3e3c3a34312b) (B 0x4b 81 (P 0x8278695f5a433f3d3c33312e2a) (B 0xa6a398975a4e4c434233 59 (P 0x454036) (P 0x82615c5840))))))
theorem ct_m30_35_102_10 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 87 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_10 = true := by rfl
def t_m30_35_102_11 : CertTree := (B 0x52504b3a3837 44 (P 0x36) (P 0x5d534f4e))
theorem ct_m30_35_102_11 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_11 = true := by rfl
def t_m30_35_102_12 : CertTree := (B 0x4b3330 81 (P 0x63605d5a57544e4845423f) (B 0x48 87 (P 0x63605d5a57544e45423f3c) (B 0x42 77 (P 0x695a4a453f39) (B 0 95 (P 0x413a3837342f) (B 0 60 (P 0x5d5652a09d9a93694a) (B 0x52 44 (P 0x63605d5a57544e4536) (B 0x4ca09a8e694e3731 51 (P 0x604d41) (B 0x9760 47 (P 0x64) (P 0x39)))))))))
theorem ct_m30_35_102_12 : checkOneKTree (-30) (107) 35 102 0x41809324021808900800000000 0x40000000000000000800000000 0x20190c324860a4c908164224804 96 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_102_12 = true := by rfl
def hp1Cert_m30_35_102 : List CertTree := [t_m30_35_102_0,t_m30_35_102_1,t_m30_35_102_2,t_m30_35_102_3,t_m30_35_102_4,t_m30_35_102_5,t_m30_35_102_6,t_m30_35_102_7,t_m30_35_102_8,t_m30_35_102_9,t_m30_35_102_10,t_m30_35_102_11,t_m30_35_102_12]

theorem checkHp1_m30_35_102 : checkKAll (-30) (107) 35 102 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 102)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_102 = true := by
  have hPc : (Nat.land 0x304841809324021808900900000000 (rangeMask 35 102)) = 0x41809324021808900800000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) = 0x40000000000000000800000000 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (-30))))) = 0x20190c324860a4c908164224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m30_35_102
  refine checkKAll_of_dirs (cs1 := [t_m30_35_102_5,t_m30_35_102_6,t_m30_35_102_7,t_m30_35_102_8,t_m30_35_102_9,t_m30_35_102_10,t_m30_35_102_11,t_m30_35_102_12]) (aBits := [44,47,51,59,60,65]) (bBits := [74,77,80,81,84,87,95,96]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m30_35_102_0 ?_; refine checkKDirList_cons_tree ct_m30_35_102_1 ?_; refine checkKDirList_cons_tree ct_m30_35_102_2 ?_; refine checkKDirList_cons_tree ct_m30_35_102_3 ?_; refine checkKDirList_cons_tree ct_m30_35_102_4 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_tree ct_m30_35_102_5 ?_; refine checkKDirList_cons_tree ct_m30_35_102_6 ?_; refine checkKDirList_cons_tree ct_m30_35_102_7 ?_; refine checkKDirList_cons_tree ct_m30_35_102_8 ?_; refine checkKDirList_cons_tree ct_m30_35_102_9 ?_; refine checkKDirList_cons_tree ct_m30_35_102_10 ?_; refine checkKDirList_cons_tree ct_m30_35_102_11 ?_; refine checkKDirList_cons_tree ct_m30_35_102_12 ?_; rfl

def hp1Cert_m30_35_107 : List CertTree :=
[(B 0x35312e2c23221f1e 60 (P 0x504e4441403d3c382d29) (B 0x8656 84 (B 0x504127 96 (P 0x391b) (P 0x45403da74b36)) D)),(B 0x83523a35342e2d2c23221f1e 60 (P 0x4b48413d373629) (B 0x504b 84 (P 0x59574127) D)),(B 0x67524b45443c36352e2d2c 60 (P 0x413829) D),(P 0x4b474544),(P 0x938d7e66605f59524b3c36352e2d2c),(P 0x504b443d),(B 0x523a35342e2d2c23221f1e 51 (P 0x38373620) (B 0x4847 60 (P 0x4b413d373629) (B 0x504b 84 (P 0x3f3d37363327) D))),(B 0x352c23221f 51 (P 0x382e20) (B 0 81 (P 0x3e) (B 0 74 (B 0xa6504f4e443d37311e19 84 (P 0x3f) (P 0x5f)) (B 0 80 (P 0x9089868281625f47) (B 0 60 (B 0x4f915a56504744412e29 84 (P 0x593f) (P 0x5f3f)) (B 0x472e 87 (B 0x62534e443c 84 (P 0x3f3a37) (B 0x777168665f42413f30 47 D (P 0x21))) (P 0x75635a979392825d534e443c)))))))]

theorem checkHp1_m30_35_107 : checkKAll (-30) (112) 35 107 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 107)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 107)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_107 = true := by rfl

def hp1Cert_m30_35_110 : List CertTree :=
[(B 0x3e3c3a32 47 D (B 0x8e5344433d34 59 D (B 0x40 87 (P 0x3f) (P 0x8551)))),(B 0x4948433e3d3c 59 D (P 0x4f4440)),(P 0x484443),(P 0x64484644433e3d3c3a),(P 0x534b4844433e3d3a),(B 0x44413e3c2e2d 44 D (P 0x974c40))]

theorem checkHp1_m30_35_110 : checkKAll (-30) (115) 35 110 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 110)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_110 = true := by rfl

def t_m30_35_116_0 : CertTree := (B 0x28221a1916 51 (P 0x47443e17) (B 0x3e23 77 (P 0x43312c13) (B 0x3d31 102 (P 0x5d4e4a1e15) (B 0x1e15 96 (P 0x4b481b) (B 0x4b36 87 (P 0x545124) (B 0x513c2d 84 (P 0x57543827) (B 0x6027 60 (P 0x504d20) D)))))))
theorem ct_m30_35_116_0 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 44 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_116_0 = true := by rfl
def t_m30_35_116_1 : CertTree := (B 0x221a 44 (P 0x58554e4d4944433d3c3834) (B 0 51 (B 0x5352483e3b3936322f2e252317 95 (P 0x28) (B 0x63464134 84 (P 0x44) (P 0x68))) (B 0x23 60 (B 0x4a483e3b3938312e2c2520 84 (P 0x44) (B 0x67 95 (P 0x28) (B 0x34 81 (P 0x4136) (B 0x36 59 (B 0x5843332b 74 (P 0x613d) (B 0x3d 80 D (B 0 87 (P 0x30) (B 0 96 (P 0x27) (B 0 102 (P 0x21) (X 0 LeafCert.inExtraK0)))))) (P 0x635c584f4c462b))))) (B 0x2c 81 (P 0x5f504d4743413e3b352a) (B 0x483e2a 102 (P 0x3fa4a09c979491524a473925211e15) (B 0x5215 84 (B 0xafa7746867666557514138 96 (P 0x4d44332e271b) (P 0x4b3a363327)) D))))))
theorem ct_m30_35_116_1 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 47 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_116_1 = true := by rfl
def t_m30_35_116_2 : CertTree := (B 0x5f3e3c3b363432312f2e2d25 84 (P 0x33) (B 0x625743 60 D D))
theorem ct_m30_35_116_2 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 51 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_116_2 = true := by rfl
def t_m30_35_116_3 : CertTree := (B 0x52252322 44 (P 0x403dac605d5c4e4b4947362e2c) (B 0x483e2d28 60 (P 0x4b4a473d3820) (B 0x4b2c 84 (P 0x3f3d38363327) D)))
theorem ct_m30_35_116_3 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 59 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_116_3 = true := by rfl
private abbrev v_m30_35_116_4 := verifyTree (-30) (121) 35 116 25 false (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) 
def t_m30_35_116_4l : CertTree := D
theorem ct_m30_35_116_4l : v_m30_35_116_4 25 0x100000000200001000000800000000 0x100800009324001000100800000000 0x80080000586080c808004004000 0x800800004000008808004004000 [(0x800800000000008008004004000,0),(0x4000000800000000000,0)] t_m30_35_116_4l = true := by rfl
def t_m30_35_116_4r : CertTree := (B 0x654d36 74 (P 0x625e56) (B 0x56 87 (P 0x30) (B 0x3c 44 D (B 0 77 (P 0x3a) (B 0 84 (P 0x33) (B 0 80 (K 0x4037) (K 0x4037)))))))
theorem ct_m30_35_116_4r : v_m30_35_116_4 25 0x100000000000001000000800000000 0x100800009124001000100800000000 0x80080000586080c808004004000 0x800800004000008808004004000 [(0x800800000000008008004004000,0),(0x4000000800000000000,0)] t_m30_35_116_4r = true := by rfl
def t_m30_35_116_4 : CertTree := (B 0x4b4a483e3b3834312e2d 81 t_m30_35_116_4l t_m30_35_116_4r)
theorem ct_m30_35_116_4 : v_m30_35_116_4 26 0x100000000000001000000800000000 0x100800009324001000100800000000 0x800900325860a4c908024004000 0x800900000000000008024004000 [(0x800000000000000008000004000,0),(0x100000000000000020000000,0),(0x800000000000000004000000,0)] t_m30_35_116_4 = true :=
  verifyTree_B (Pr1 := 0x100000000000001000000800000000) (Pc1 := 0x100800009324001000100800000000) (rem1 := 0x800900325860a4c908024004000) (m1 := 0x800900000000000008024004000) (c1 := [(0x800000000000000008000004000,0),(0x100000000000000020000000,0),(0x800000000000000004000000,0)]) (r2 := 0x80080000586080c808004004000) (m2 := 0x800800004000008808004004000) (c2 := [(0x800800000000008008004004000,0),(0x4000000800000000000,0)]) rfl rfl rfl ct_m30_35_116_4l ct_m30_35_116_4r
theorem ct_m30_35_116_4_k : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 60 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) false t_m30_35_116_4 = true :=
  checkOneKTree_of_verify (Pr2 := 0x100000000000001000000800000000) (Pc2 := 0x100800009324001000100800000000) (r2 := 0xa04a01908325860a4c908124224804) (m2 := 0) (c2 := []) (r3 := 0x800900325860a4c908024004000) (m3 := 0x800900000000000008024004000) (c3 := [(0x800000000000000008000004000,0),(0x100000000000000020000000,0),(0x800000000000000004000000,0)]) rfl rfl rfl ct_m30_35_116_4
def t_m30_35_116_5 : CertTree := (P 0x4b443c382d2c)
theorem ct_m30_35_116_5 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 84 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_116_5 = true := by rfl
def t_m30_35_116_6 : CertTree := (B 0x514e473c3b38312e 81 D (B 0x5d564d 84 (P 0x3330) D))
theorem ct_m30_35_116_6 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 87 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_116_6 = true := by rfl
def t_m30_35_116_7 : CertTree := (B 0x433c383127 60 (P 0x483e3b29) (B 0x4d3b2c 59 (P 0x2b28) (B 0x28 84 (P 0x423e30) D)))
theorem ct_m30_35_116_7 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 95 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_116_7 = true := by rfl
def t_m30_35_116_8 : CertTree := (B 0x483e312e2d 84 (P 0x53514b4433) (B 0x89665c43383433 60 (B 0x5a3b 44 (P 0x3d) (P 0x3d)) D))
theorem ct_m30_35_116_8 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 96 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_116_8 = true := by rfl
def t_m30_35_116_9 : CertTree := (B 0x2c2322211a16 51 (P 0x2f2e201f17) (B 0 96 (P 0x3331302e1b) (B 0 60 (P 0x4b4a473e3b3831302e2920) (B 0xb5a39c994a 87 (P 0x47443c) (B 0x6091563c2d 59 (P 0x28) (B 0x5d 44 (P 0x786747402e27) (B 0x2e27 84 (P 0x4130) (B 0x464230 81 (B 0x3e33 74 (P 0x4f) (B 0x45 95 (B 0x5a 77 (B 0 80 D (X 0 LeafCert.inExtraK0)) (P 0x37)) (P 0x25))) (P 0x533e33)))))))))
theorem ct_m30_35_116_9 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 102 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_116_9 = true := by rfl
def t_m30_35_116_10 : CertTree := (B 0x2c23221e1a1916 102 (P 0x8e4e4a15) (B 0x2d2515 74 (P 0x4931) (B 0x31 81 (P 0x49463e2a) (B 0x45 87 (P 0x494624) (B 0x3c 60 (P 0x494629) (B 0x563b 84 (B 0x6866655e504238 80 (P 0x2b) (P 0x614f493d)) D))))))
theorem ct_m30_35_116_10 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 107 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_116_10 = true := by rfl
def t_m30_35_116_11 : CertTree := (B 0x3e312c27 87 (P 0x4e99918d523c) (B 0x3c 95 (P 0x9152463b38) (B 0x34 51 (P 0x47413b2f) (B 0 102 (P 0x623d9a60524e443b302d) (B 0x2d 96 (P 0x4b453b3833) (B 0x9391524b36 60 (P 0x4a38) (B 0 84 (P 0x513f) D)))))))
theorem ct_m30_35_116_11 : checkOneKTree (-30) (121) 35 116 0x104841809324021808900800000000 0x100000000000000000000800000000 0xa04a01908325860a4c908164224804 110 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) true t_m30_35_116_11 = true := by rfl
def hp1Cert_m30_35_116 : List CertTree := [t_m30_35_116_0,t_m30_35_116_1,t_m30_35_116_2,t_m30_35_116_3,t_m30_35_116_4,t_m30_35_116_5,t_m30_35_116_6,t_m30_35_116_7,t_m30_35_116_8,t_m30_35_116_9,t_m30_35_116_10,t_m30_35_116_11]

theorem checkHp1_m30_35_116 : checkKAll (-30) (121) 35 116 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 116)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_116 = true := by
  have hPc : (Nat.land 0x304841809324021808900900000000 (rangeMask 35 116)) = 0x104841809324021808900800000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) = 0x100000000000000000000800000000 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (-30))))) = 0xa04a01908325860a4c908164224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m30_35_116
  refine checkKAll_of_dirs (cs1 := [t_m30_35_116_5,t_m30_35_116_6,t_m30_35_116_7,t_m30_35_116_8,t_m30_35_116_9,t_m30_35_116_10,t_m30_35_116_11]) (aBits := [44,47,51,59,60,65,74]) (bBits := [77,80,81,84,87,95,96,102,107,110]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m30_35_116_0 ?_; refine checkKDirList_cons_tree ct_m30_35_116_1 ?_; refine checkKDirList_cons_tree ct_m30_35_116_2 ?_; refine checkKDirList_cons_tree ct_m30_35_116_3 ?_; refine checkKDirList_cons_tree ct_m30_35_116_4_k ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m30_35_116_5 ?_; refine checkKDirList_cons_tree ct_m30_35_116_6 ?_; refine checkKDirList_cons_tree ct_m30_35_116_7 ?_; refine checkKDirList_cons_tree ct_m30_35_116_8 ?_; refine checkKDirList_cons_tree ct_m30_35_116_9 ?_; refine checkKDirList_cons_tree ct_m30_35_116_10 ?_; refine checkKDirList_cons_tree ct_m30_35_116_11 ?_; rfl

def hp1Cert_m30_35_117 : List CertTree :=
[(B 0x3c2722 51 (P 0x43322d25) (B 0 47 (B 0x54514e4b4845423f36342e2d 84 (P 0x53) (P 0x43)) (B 0x21 96 (P 0x8969545251483f3d3634332e2d2a) (B 0x4b 81 (P 0xa1a09e9d8f7d695a51483f39) (B 0x48 107 (B 0x4140352c281f 84 (P 0x50) (B 0x978f5f3f36 59 (P 0x554637) (P 0x635e4f4637))) (B 0x4037281f 95 (P 0x43a37f695351413834) (B 0x6951342b 80 (P 0x3a) (B 0x43 102 (P 0x423324) (B 0x4c3324 59 (P 0x582d) (P 0x6455452d)))))))))),(P 0x549757514b4845423f3c363430),(P 0x3e3d3c3a323130),(B 0x34333130 60 (P 0x6463605d5554504e472e) (B 0x605d554e372e 74 (P 0x45403c) (P 0x857c7864633c))),(P 0x7d659a975655504734333130),(P 0x88855e58575337),(B 0x559a9853413834333130 81 (P 0x42) (P 0x5a)),(B 0x52483f3d 77 (P 0x4a) (P 0x5f)),(B 0x313028 96 (P 0x514b483f3d3634332a) (B 0x33 95 (P 0x699a984e4138342b) (B 0x51342b 74 (P 0x9a4e49403c) (B 0x3c 51 (P 0x3e3a2e25) (B 0 59 (B 0x636055 77 (P 0x483d362e) (P 0x77673d)) (P 0x85552d)))))),(B 0x352c2822 47 (P 0x2a) (B 0x3021 95 (P 0x663c3a34) (B 0x4434 51 (P 0x382e25) (B 0 60 (P 0x6e685f3da65047413c38) (B 0x9747412e 84 (P 0x776867665f59503f) (P 0x5d544b459e7e665f503f)))))),(P 0x5344433e),(B 0x3c3b31302c24232221 51 (P 0x473e2f2e) (B 0x2e 96 (P 0x4d3e38) (B 0x33 95 (P 0x4b3e38) (B 0x34 110 (P 0x4b3e3825) (B 0x3e3d 102 (P 0x564e2d) (B 0x2d 44 (P 0x4b3f3827) (B 0 84 (P 0x8784683f) (B 0x3f 60 (B 0x85655038 47 (P 0x2a) (P 0x57)) D))))))))]

theorem checkHp1_m30_35_117 : checkKAll (-30) (122) 35 117 (Nat.land 0x304841809324021808900900000000 (rangeMask 35 117)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 117)) (-30))))) (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) hp1Cert_m30_35_117 = true := by rfl

def hp0Cert_m30_35 : List (List CertTree) := [hp1Cert_m30_35_60,hp1Cert_m30_35_74,hp1Cert_m30_35_77,hp1Cert_m30_35_80,hp1Cert_m30_35_81,hp1Cert_m30_35_84,hp1Cert_m30_35_87,hp1Cert_m30_35_95,hp1Cert_m30_35_96,hp1Cert_m30_35_102,hp1Cert_m30_35_107,hp1Cert_m30_35_110,hp1Cert_m30_35_116,hp1Cert_m30_35_117]

theorem checkHp0_m30_35 : checkHp0Cert (-30) 0x304841809324021808900900000000 35 (inExtraK0 (-30)) (inExtra (-30)) (inLoss (-30)) [44,47,51,59,60,65,74,77,80,81,84,87,95,96,102,107,110,116,117] hp0Cert_m30_35 = true := by
  unfold hp0Cert_m30_35
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_60 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m30_35_117 ?_
  rfl

end Gk04
