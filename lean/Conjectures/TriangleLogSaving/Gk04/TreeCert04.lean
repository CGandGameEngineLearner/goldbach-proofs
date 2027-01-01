import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m55_57_60 : List CertTree :=
[]

theorem checkHp1_m55_57_60 : checkKAll (-55) (62) 57 60 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 60)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 60)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 60)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_60 = true := by rfl

def hp1Cert_m55_57_66 : List CertTree :=
[(X 0x615d5b585554514f4e4c4b49 LeafCert.inExtraK0)]

theorem checkHp1_m55_57_66 : checkKAll (-55) (68) 57 66 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 66)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 66)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_66 = true := by rfl

def hp1Cert_m55_57_72 : List CertTree :=
[]

theorem checkHp1_m55_57_72 : checkKAll (-55) (74) 57 72 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 72)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 72)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 72)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_72 = true := by rfl

def hp1Cert_m55_57_81 : List CertTree :=
[(B 0x705d5b5a58524f4c4946403d3a39 66 D (P 0x45))]

theorem checkHp1_m55_57_81 : checkKAll (-55) (83) 57 81 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 81)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 81)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 81)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_81 = true := by rfl

def hp1Cert_m55_57_84 : List CertTree :=
[(B 0x605d58524f4c4943403d3a39 66 (P 0x3c) (P 0x4e45)),(B 0x5543403c3a34 72 (B 0x73514e4945 60 (P 0x584f4c) (P 0x46)) (B 0x6a635a4c493f 60 (P 0x4645) (P 0x6d5b575448))),(B 0x4f4c4b4943403d3a39 66 (P 0x514e) (B 0x45 72 (X 0x51 LeafCert.inExtraK0) (P 0x585451)))]

theorem checkHp1_m55_57_84 : checkKAll (-55) (86) 57 84 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 84)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_84 = true := by rfl

def hp1Cert_m55_57_87 : List CertTree :=
[(B 0x4c49 66 (B 0x514e 72 (P 0x58) (P 0x58)) (P 0x55514e)),(B 0x4540 60 (P 0x575552514e3f) D),(B 0x494645403f3a 60 (P 0x57554f4c) D),(B 0x4c49 66 (P 0x55514e) (P 0x55514e))]

theorem checkHp1_m55_57_87 : checkKAll (-55) (89) 57 87 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 87)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_87 = true := by rfl

def hp1Cert_m55_57_99 : List CertTree :=
[(B 0x312e2b2a 66 (P 0x58575487735b514e4b453c393633302d) (B 0 87 (B 0x73514b453c3937363330 81 (P 0x87645b5a52) (B 0 72 (B 0 84 (X 0x493d3a (LeafCert.neither [21] [(30,[(-69,1)])] [30] [[(21,1),(30,2),(39,-1),(47,-1),(50,-1),(54,-1),(59,1),(71,1),(74,1),(77,-1),(80,1)]] 0 1 [(-69,1)])) (P 0x46433a)) (P 0x5d403d))) (B 0x873730 81 (B 0x5a523c 72 (P 0x4f4b4845403d393633) (B 0x4f403d 84 (P 0x46453f3633) (X 0x4e4b49453a33 LeafCert.inExtraK0))) (P 0x736f4f49817e785d5a524b3c39)))),(B 0x312e2b25 87 (B 0x55498752403d3c3a373027 81 (P 0x4645) (B 0x6d5d5a 84 (P 0x4c4533) (B 0x4533 72 (P 0x43) (X 0 LeafCert.inExtraK0)))) (B 0x403027 81 (B 0x87577372665a523c392d 72 (P 0x5d6d6758) (P 0x6d5d544f43)) (B 0x57735a523d3c2d 72 (P 0x55544e4536) (B 0 84 (P 0x433a36332a) (K 0x6f5d55544e36332a))))),(B 0x85764e403f3a3431302e2b 81 (P 0x4c4b433d) (P 0x514946433d)),(P 0x67645d5a514b49403c39),(B 0x54857e78765b58554e49403f3a393431302e2b 81 D (K 0)),(B 0x6f555249403f3d3a373431302e2b 81 (P 0x2d) (P 0x5d58575133))]

theorem checkHp1_m55_57_99 : checkKAll (-55) (101) 57 99 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 99)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_99 = true := by rfl

def hp1Cert_m55_57_102 : List CertTree :=
[(P 0x584c4946403f3d3a393736),(B 0x312e 60 (P 0x5d5b58575249464340813d3430) (B 0x3430 84 (P 0x5857524e494640814c433f36) (P 0x5a54524e45433f36))),(P 0x4e45),(B 0x5a5246453f3a 60 (P 0x5b584b43) (P 0x49483c)),(B 0x3f3a 60 (P 0x4e46) (P 0x4f725b57554c4643)),(P 0x4e45),(B 0x3936 66 (B 0x814e48453d 81 (B 0x46 87 (B 0 72 (P 0x40) (B 0 84 (P 0x43) (X 0 LeafCert.inExtraK0))) (P 0x49)) (P 0x5446)) (B 0x3d3a 87 (P 0x524e4845) (B 0x76736a55 81 (B 0x46 72 (P 0x40) (B 0 84 (P 0x43) (X 0 LeafCert.inExtraK0))) (P 0x5a46))))]

theorem checkHp1_m55_57_102 : checkKAll (-55) (104) 57 102 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 102)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_102 = true := by rfl

def t_m55_57_105_0 : CertTree := (B 0x312e2b28251f 66 (B 0x3a 99 (P 0x5d4c43877e7b755a363330) (B 0x88363430 81 (P 0x514b48453f3c) (B 0x46 87 (P 0x5a523c) (B 0x5d3c 72 (P 0x4b48403f39) (P 0x57514b40))))) (B 0x3a37 87 (B 0x55 99 (P 0x58524b453f393633302421) (B 0x3421 72 (P 0x6d5d5a5754524f4c46403d) (B 0x5a40392a 81 (P 0x524b463f3c2d) (P 0x8e6a5857524b46)))) (B 0x5a522d 72 (P 0x4e403c27) (B 0x402a 81 (P 0x705b58514f46433f3c34) (P 0x785b574b46)))))
theorem ct_m55_57_105_0 : checkOneKTree (-55) (107) 57 105 0x248009201041200000000000000 0x200000000000200000000000000 0x190c325860848908964224800 60 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_105_0 = true := by rfl
def t_m55_57_105_1 : CertTree := (B 0x30 60 (P 0x5b5a575554514b48453f3c8836) (B 0x885a31 84 (B 0x453f3a 87 (B 0x847b5548 72 (P 0x513c34) (P 0x494334)) (P 0x72555148403c37)) D))
theorem ct_m55_57_105_1 : checkOneKTree (-55) (107) 57 105 0x248009201041200000000000000 0x200000000000200000000000000 0x190c325860848908964224800 66 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_105_1 = true := by rfl
def t_m55_57_105_2 : CertTree := (B 0x2e2b 81 (P 0x5754514b48453f3c39) (B 0 60 (B 0x3d343331 87 (B 0 84 (P 0x4f4e4c4b4948453f3930) (P 0x57524c4b464543403f3a30)) (P 0x58574b7f524e3937)) (B 0x825a4b463d343331 84 (P 0x5b4c403f3a) D)))
theorem ct_m55_57_105_2 : checkOneKTree (-55) (107) 57 105 0x248009201041200000000000000 0x200000000000200000000000000 0x190c325860848908964224800 72 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_105_2 = true := by rfl
def t_m55_57_105_3 : CertTree := (B 0x5451403f3c39 60 (B 0x584e4945433a3431 81 (K 0) (P 0x48)) (P 0x494845363431))
theorem ct_m55_57_105_3 : checkOneKTree (-55) (107) 57 105 0x248009201041200000000000000 0x200000000000200000000000000 0x190c325860848908964224800 84 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_57_105_3 = true := by rfl
def t_m55_57_105_4 : CertTree := (B 0x392e 60 (P 0x6d6a69665a57373431) (B 0x3c373431 81 (P 0x5d5b524f4b463f33) (P 0x5451487c76524f4b4633)))
theorem ct_m55_57_105_4 : checkOneKTree (-55) (107) 57 105 0x248009201041200000000000000 0x200000000000200000000000000 0x190c325860848908964224800 87 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_57_105_4 = true := by rfl
def t_m55_57_105_5 : CertTree := (B 0x2b25 60 (B 0x27 87 (B 0x453933302d 66 (P 0x5b5a58555452514b48) (P 0x555452514b483c)) (B 0 66 (P 0x5b5a5857555451484588854e3c302d) (B 0x37 72 (B 0x318d875a57514e3933302d 81 (P 0x3d) (P 0x5b493d)) (B 0x5d5b585446438a877e6a69665a572d2a 81 D (B 0 84 (X 0 LeafCert.inExtraK0) (P 0x30)))))) (B 0x883f393631302d27 66 (P 0x5b58575554514b4845) (B 0x2e 72 (P 0x575554514b4845) (B 0x34 84 (P 0x705b5754514e483a) (B 0x5554483a 87 (B 0x524540 81 (P 0x46) (P 0x46)) (P 0x57524540))))))
theorem ct_m55_57_105_5 : checkOneKTree (-55) (107) 57 105 0x248009201041200000000000000 0x200000000000200000000000000 0x190c325860848908964224800 99 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_57_105_5 = true := by rfl
def t_m55_57_105_6 : CertTree := (B 0x312e2b28251f 66 (B 0x3a37 87 (P 0x5a55524836) (P 0x5b574f437e7b755a553c)) (B 0x3a37 72 (P 0x6d675d5b5a5857524f874643403d) (B 0x5a2a 87 (P 0x3936338e7c575552403c) (B 0x5752402d 99 (P 0x5451392421) (P 0x544f4643342421)))))
theorem ct_m55_57_105_6 : checkOneKTree (-55) (107) 57 105 0x248009201041200000000000000 0x200000000000200000000000000 0x190c325860848908964224800 102 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_57_105_6 = true := by rfl
def hp1Cert_m55_57_105 : List CertTree := [t_m55_57_105_0,t_m55_57_105_1,t_m55_57_105_2,t_m55_57_105_3,t_m55_57_105_4,t_m55_57_105_5,t_m55_57_105_6]

theorem checkHp1_m55_57_105 : checkKAll (-55) (107) 57 105 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 105)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_105 = true := by
  have hPc : (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 105)) = 0x248009201041200000000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) = 0x200000000000200000000000000 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (-55))))) = 0x190c325860848908964224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m55_57_105
  refine checkKAll_of_dirs (cs1 := [t_m55_57_105_3,t_m55_57_105_4,t_m55_57_105_5,t_m55_57_105_6]) (aBits := [60,66,72]) (bBits := [84,87,99,102]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m55_57_105_0 ?_; refine checkKDirList_cons_tree ct_m55_57_105_1 ?_; refine checkKDirList_cons_tree ct_m55_57_105_2 ?_; rfl
  · refine checkKDirList_cons_tree ct_m55_57_105_3 ?_; refine checkKDirList_cons_tree ct_m55_57_105_4 ?_; refine checkKDirList_cons_tree ct_m55_57_105_5 ?_; refine checkKDirList_cons_tree ct_m55_57_105_6 ?_; rfl

def t_m55_57_120_0 : CertTree := (B 0x403734312e2b28272522211f 66 (P 0x58554f4c493d24) (B 0x24 84 (P 0x4539) (B 0x4f36 81 (P 0x4539) (B 0 99 (B 0x4c33 102 (P 0x45) (P 0x30)) (P 0x5d4c4533)))))
theorem ct_m55_57_120_0 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 60 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_120_0 = true := by rfl
def t_m55_57_120_1 : CertTree := (B 0x2b28251f1c161210 102 (B 0x311e18 84 (P 0x7c6a635b5752493d8d87844f403a) (B 0x3f 87 (B 0x9755362d 99 (P 0x514e48453c34332a) (B 0x6d525148453c3430 72 D (B 0 81 (B 0 105 D (K 0)) (P 0x49)))) (P 0x5857514f493d8d87847b5552))) (B 0x31 84 (B 0x5a736a635b57524c493d8d87844f403a 72 (P 0x21) (P 0x453f)) (B 0 87 (B 0x40 105 (P 0x877f735a55524e3f2d27) (B 0 72 (B 0x524e433c2e2d2a15 81 D (P 0x4b)) (B 0x3f2e 81 (P 0x453c3733302d2a241e) (B 0x7f5a585554524e4c372d2a 99 (P 0x34) (K 0))))) (B 0x555240 99 (B 0x519a27 81 (P 0x483c393430241b) (P 0x49483430a097764c3c)) (B 0x4934 72 (P 0x514f453f3d3730211b) (P 0x4e24a0918d847357514f4c3d))))))
theorem ct_m55_57_120_1 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 66 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_120_1 = true := by rfl
def t_m55_57_120_2 : CertTree := (B 0x2e2b 87 (B 0x55524b3c39 84 (P 0x3a36) (P 0x4e43)) (B 0x87845243403d 84 (P 0x3f) (P 0x54)))
theorem ct_m55_57_120_2 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 72 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_120_2 = true := by rfl
def t_m55_57_120_3 : CertTree := (B 0x5a393734312b28251f 72 (P 0x457f6c67574c4b33302e) (P 0x76734c4b49463c2e))
theorem ct_m55_57_120_3 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 81 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_120_3 = true := by rfl
def t_m55_57_120_4 : CertTree := (B 0x857c5b4c498d4f403a3734312d2b2825 72 D (P 0x4843))
theorem ct_m55_57_120_4 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 84 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_120_4 = true := by rfl
def t_m55_57_120_5 : CertTree := (P 0x4c49403d3c393734312725)
theorem ct_m55_57_120_5 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 87 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_57_120_5 = true := by rfl
def t_m55_57_120_6 : CertTree := (B 0x312b28251f1c 84 (P 0x5a5857524e4c49438d87844f403a) (B 0 72 (B 0x4f4e492e21 81 (P 0x4339372a1e) (P 0x645d584b453f37331e)) (B 0x4e432e21 81 (P 0x453c372d2a1e) (B 0x5d7f725a584c372a1e 87 (P 0x3d) (X 0 LeafCert.inExtraK0)))))
theorem ct_m55_57_120_6 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 99 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_57_120_6 = true := by rfl
def t_m55_57_120_7 : CertTree := (B 0x312b2825 84 (P 0x635b575549468d87844f403a) (B 0x3f362d 72 (P 0x4b45433c39) (B 0x57432e 81 (B 0x5a46453c3733 87 (P 0x3d) (B 0 99 (P 0x34) (K 0))) (P 0x4f4b4637))))
theorem ct_m55_57_120_7 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 102 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_57_120_7 = true := by rfl
def t_m55_57_120_8 : CertTree := (B 0x2e2b 87 (P 0x87846c5a5243403d39) (B 0x5240 102 (P 0x675a5755312d) (P 0x5d5754458b885a312d)))
theorem ct_m55_57_120_8 : checkOneKTree (-55) (122) 57 120 0x1000248009201041200000000000000 0x1000000000000000200000000000000 0x304a0190c32584084c908964224820 105 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_57_120_8 = true := by rfl
def hp1Cert_m55_57_120 : List CertTree := [t_m55_57_120_0,t_m55_57_120_1,t_m55_57_120_2,t_m55_57_120_3,t_m55_57_120_4,t_m55_57_120_5,t_m55_57_120_6,t_m55_57_120_7,t_m55_57_120_8]

theorem checkHp1_m55_57_120 : checkKAll (-55) (122) 57 120 (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 120)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_57_120 = true := by
  have hPc : (Nat.land 0x1000248009201041200000000000000 (rangeMask 57 120)) = 0x1000248009201041200000000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) = 0x1000000000000000200000000000000 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (-55))))) = 0x304a0190c32584084c908964224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m55_57_120
  refine checkKAll_of_dirs (cs1 := [t_m55_57_120_6,t_m55_57_120_7,t_m55_57_120_8]) (aBits := [60,66,72,81,84,87]) (bBits := [99,102,105]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m55_57_120_0 ?_; refine checkKDirList_cons_tree ct_m55_57_120_1 ?_; refine checkKDirList_cons_tree ct_m55_57_120_2 ?_; refine checkKDirList_cons_tree ct_m55_57_120_3 ?_; refine checkKDirList_cons_tree ct_m55_57_120_4 ?_; refine checkKDirList_cons_tree ct_m55_57_120_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m55_57_120_6 ?_; refine checkKDirList_cons_tree ct_m55_57_120_7 ?_; refine checkKDirList_cons_tree ct_m55_57_120_8 ?_; rfl

def hp0Cert_m55_57 : List (List CertTree) := [hp1Cert_m55_57_60,hp1Cert_m55_57_66,hp1Cert_m55_57_72,hp1Cert_m55_57_81,hp1Cert_m55_57_84,hp1Cert_m55_57_87,hp1Cert_m55_57_99,hp1Cert_m55_57_102,hp1Cert_m55_57_105,hp1Cert_m55_57_120]

theorem checkHp0_m55_57 : checkHp0Cert (-55) 0x1000248009201041200000000000000 57 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [60,66,72,81,84,87,99,102,105,120] hp0Cert_m55_57 = true := by
  unfold hp0Cert_m55_57
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_57_120 ?_
  rfl

def hp1Cert_m55_60_66 : List CertTree :=
[]

theorem checkHp1_m55_60_66 : checkKAll (-55) (71) 60 66 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 66)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 66)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 66)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_66 = true := by rfl

def hp1Cert_m55_60_72 : List CertTree :=
[]

theorem checkHp1_m55_60_72 : checkKAll (-55) (77) 60 72 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 72)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 72)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 72)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_72 = true := by rfl

def hp1Cert_m55_60_81 : List CertTree :=
[(B 0x5a55524c4845 72 (P 0x5b57514f4e46) (P 0x514f4e4946)),(P 0x4948)]

theorem checkHp1_m55_60_81 : checkKAll (-55) (86) 60 81 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 81)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 81)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 81)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_81 = true := by rfl

def hp1Cert_m55_60_84 : List CertTree :=
[(B 0x524f4e4c4948433d3c3a373634312e 72 (X 0x6a584b453f33 LeafCert.inExtraK0) (P 0x57513933)),(B 0x4f4c 66 (P 0x5b5855524e) (B 0x5d5a524b 72 (P 0x58) (P 0x54)))]

theorem checkHp1_m55_60_84 : checkKAll (-55) (89) 60 84 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 84)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 84)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_84 = true := by rfl

def hp1Cert_m55_60_87 : List CertTree :=
[(P 0x5a55524e4c4b4845403f),(P 0x585554524f4c494645),(P 0x55524e4c4b4845403f),(P 0x706d6a675d5b585755524f4c4943403d3a373431)]

theorem checkHp1_m55_60_87 : checkKAll (-55) (92) 60 87 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 87)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 87)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_87 = true := by rfl

def hp1Cert_m55_60_99 : List CertTree :=
[(B 0x433d3a373431302e 81 (P 0x524e4b4845) (B 0x5a524b3c 72 (P 0x4f4845) (B 0x574f4e39 84 (P 0x4c36) (B 0x54 87 (P 0x58) (P 0x5549))))),(P 0x4b),(P 0x635d5a524c46433d3c),(P 0x554c7673704e3f3d37),(P 0x4b)]

theorem checkHp1_m55_60_99 : checkKAll (-55) (104) 60 99 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 99)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 99)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 99)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_99 = true := by rfl

def hp1Cert_m55_60_102 : List CertTree :=
[(B 0x36333130 87 (B 0x544e4b48453f3c 81 (B 0x8452 84 (P 0x554c43) (P 0x5543)) (P 0x6f66645d5a52)) (B 0x4e3c37 81 (P 0x58575554524b48453f) (B 0x55545248 72 (P 0x58574b453f3934) (B 0x4b34 84 (P 0x4645403f3a) (P 0x514c453f3a))))),(B 0x34312e2822 87 (P 0x5a5754514e4b48453f3c39373624) (B 0x4e3937 84 (P 0x4b48857f76554c46433f3a33302d27) (P 0x706a5b5857554f4945403f3c3a302d27))),(B 0x57513f8e7e76554c494843403a3736343331302e28 81 (P 0x5846) (K 0x46)),(B 0x3c3734312e28 81 (P 0x5251463f3d33) (P 0x675b5a585552463d3933)),(B 0x34312e2b282722 66 (B 0x3a37 81 (P 0x55544e4b4846453936) (B 0x46 84 (P 0x55544e4b48453936) (P 0x5d49857e786f695a5755))) (B 0x3a3724 87 (B 0x4e4b48453c393633 72 (P 0x544f3d) (P 0x49403d)) (B 0x2d 72 (P 0x4e4c494643403d3c3633) (B 0x6a67554f3d 81 (P 0x584b4846453c39) (P 0x584b484639)))))]

theorem checkHp1_m55_60_102 : checkKAll (-55) (107) 60 102 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 102)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 102)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_102 = true := by rfl

def hp1Cert_m55_60_105 : List CertTree :=
[(B 0x3d3c373634 72 (P 0x5a57514b48453f39) (B 0x463a 81 (P 0x78514b453f) (P 0x78514b7c765a))),(B 0x37312e2d 81 (P 0x4b484645) (B 0 66 (B 0x5a4e463d3a34 84 (P 0x4b4533) (P 0x7058574f453f36)) (B 0x463d3a34 84 (P 0x4b48453633) (P 0x78706d6a695d5b584f4533)))),(B 0x5843877e69544c48463f3736 66 (P 0x39) (K 0x45)),(B 0x58545248463f3736 66 (P 0x3934) (P 0x4b45433d34)),(P 0x48464340),(B 0x3d3c373634 72 (P 0x7876704e463a) (P 0x5a57514b48453f39)),(B 0x312e282522 72 (B 0x3c 87 (P 0x5a5752514e4b4845403f33) (B 0x81403f 99 (B 0x36 66 (B 0x6d543d37 81 (P 0x574b45) (P 0x5b514f4b)) (P 0x483433)) (P 0x5a57514e4b48453936))) (B 0x2a 87 (B 0x5552433d3a878446403f302d 99 D (B 0x4c 66 D (P 0x24))) (B 0x30 66 (B 0x3a 99 (P 0x514e4b48453d393736343324) (B 0x5754513f3d3c342d27 84 (P 0x49464543) (P 0x7672706f5b55))) (B 0x57523d3a372d 99 (P 0x55514f453427) (P 0x584e4b48453f36343324)))))]

theorem checkHp1_m55_60_105 : checkKAll (-55) (110) 60 105 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 105)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 105)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 105)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_105 = true := by rfl

def hp1Cert_m55_60_120 : List CertTree :=
[(B 0x312e282725 102 (P 0x52514b7f4e48453f363330) (B 0x30 72 (P 0x57514e48453c3934332a) (B 0x3a 105 (P 0x48453c36338e846957) (B 0x3c372d 84 (P 0x514b45403633) (B 0x875136 81 (P 0x54524e4b) (P 0x4c7e5a4b)))))),(B 0x453c39 102 (P 0x3a) (B 0 105 (B 0x705a4846 87 (P 0x43) (P 0x52)) (P 0x4b4837))),(P 0x814b494846453d3c),(B 0x453c 81 (P 0x48) (P 0x6c635b54514c)),(P 0x403c),(P 0x814b4946453d3c),(B 0x695a4e4b48453f3c3633 87 (P 0x3a) (P 0x55)),(B 0x2e 102 (B 0x7f5a4e48453f363130 87 (P 0x69573a) (P 0x523a)) (B 0x3130 87 (P 0x76734e85523a39) (B 0x5a57483a 84 (P 0x45403736) (B 0x4b874c3736 81 (P 0x433c) (B 0 99 (P 0x33) (X 0 LeafCert.inExtraK0))))))]

theorem checkHp1_m55_60_120 : checkKAll (-55) (125) 60 120 (Nat.land 0x1000248009201041200000000000000 (rangeMask 60 120)) (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 120)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 60) (Nat.shiftLeft 1 120)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_60_120 = true := by rfl

def hp0Cert_m55_60 : List (List CertTree) := [hp1Cert_m55_60_66,hp1Cert_m55_60_72,hp1Cert_m55_60_81,hp1Cert_m55_60_84,hp1Cert_m55_60_87,hp1Cert_m55_60_99,hp1Cert_m55_60_102,hp1Cert_m55_60_105,hp1Cert_m55_60_120]

theorem checkHp0_m55_60 : checkHp0Cert (-55) 0x1000248009201041200000000000000 60 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [66,72,81,84,87,99,102,105,120] hp0Cert_m55_60 = true := by
  unfold hp0Cert_m55_60
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_60_120 ?_
  rfl

def hp1Cert_m55_66_84 : List CertTree :=
[(P 0x5b575452514e4c4b),(B 0x72665a5452514e4c4b4845 72 (P 0x40) (P 0x5843))]

theorem checkHp1_m55_66_84 : checkKAll (-55) (95) 66 84 (Nat.land 0x1000248009201041200000000000000 (rangeMask 66 84)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_66_84 = true := by rfl

def hp1Cert_m55_66_87 : List CertTree :=
[(B 0x7f48453f3a3734302e28 72 (B 0x4e4b40 81 (P 0x55545246433d) (P 0x555452463d)) (B 0x5d546a55524e4b434036 81 (P 0x463d) (P 0x493d)))]

theorem checkHp1_m55_66_87 : checkKAll (-55) (98) 66 87 (Nat.land 0x1000248009201041200000000000000 (rangeMask 66 87)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 87)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 87)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_66_87 = true := by rfl

def hp1Cert_m55_66_99 : List CertTree :=
[(B 0x4e3d3a 87 (P 0x605d57514b48453f) (B 0x4340 81 (P 0x52514b4845) (P 0x725a5752514b))),(P 0x524e4c4b49484645433d3c3a39373634),(P 0x544e4c4b49484645433d3c3a39373634),(B 0x726a555243403d3c3a37342e2b28 81 (P 0x735a4e4b453f30) (P 0x8b887c6d5d5a4b39))]

theorem checkHp1_m55_66_99 : checkKAll (-55) (110) 66 99 (Nat.land 0x1000248009201041200000000000000 (rangeMask 66 99)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_66_99 = true := by rfl

def hp1Cert_m55_66_102 : List CertTree :=
[(B 0x884b3936343130 84 (B 0x55514e45403f 87 (P 0x5a585452) (B 0x5b5452 81 D (X 0x3d (LeafCert.neither [21] [(39,[(-63,1)])] [39] [[(21,1),(26,-1),(32,-1),(39,2),(50,1),(57,-1),(74,1),(80,1),(86,-1),(87,-1),(92,1)]] 0 1 [(-63,1)])))) (P 0x755b5a5754514e45403f)),(P 0x514e4b4645433f3d3c393734),(P 0x524e4b4645433f3d3c393734),(B 0x463d3a37363431 81 (P 0x5a54514e4b45) (B 0x5a 72 (B 0x4c4b4945434039 84 D (B 0 87 D (X 0 LeafCert.inExtraK0))) (P 0x5754524c4b494339)))]

theorem checkHp1_m55_66_102 : checkKAll (-55) (113) 66 102 (Nat.land 0x1000248009201041200000000000000 (rangeMask 66 102)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_66_102 = true := by rfl

def hp1Cert_m55_66_105 : List CertTree :=
[(B 0x3a393734 84 (B 0x574e4b3f3c 87 (P 0x52514340) (P 0x6a615d55)) D),(B 0x5a 72 (P 0x556957514e4b3f3c) (P 0x5b58706d6a54527f7e7c5745)),(P 0x5a554e4b453f3c3a),(P 0x5a55524e4b453f3c3a),(B 0x3a393734 81 (P 0x6a5d5b5a574e4b3f3c) (B 0x765a574e4b3d3c 84 (P 0x55514f46) (B 0x4f 87 (P 0x4c4340) (P 0x514943)))),(B 0x31302d2a 84 (B 0x4e4b3f3c3633 72 (B 0x54402e 99 (B 0x5751 81 (B 0x5234 87 (P 0x43) (P 0x4c3a)) (P 0x725234)) (P 0x4c2b)) (B 0x57542e 99 (P 0x3d2b) (B 0x51 81 (B 0x464334 87 (K 0) (P 0x49)) (P 0x6c5d5b5a4634)))) (B 0 81 (B 0x4e4b857f7c48 72 (B 0x5a5440342e 99 (P 0x665857514f) (P 0x2b)) (B 0x785a5754342e 87 (P 0x63605d37) (B 0x845d3a 99 (P 0x3d) (P 0x4c)))) (B 0x4b3c 87 (B 0x5a524e3f3633 72 (P 0x55403a342e) (B 0x5b54433a342e 99 (P 0x2b) (P 0x3d))) (B 0x3a87523f37 99 (B 0x615d36 72 (P 0x493d332e) (P 0x574f4c4643392b)) (B 0x437e615b4c36 72 (X 0x4e462b LeafCert.inExtraK0) (P 0x4f494633))))))]

theorem checkHp1_m55_66_105 : checkKAll (-55) (116) 66 105 (Nat.land 0x1000248009201041200000000000000 (rangeMask 66 105)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 105)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_66_105 = true := by rfl

private abbrev v_m55_66_120_0 := verifyTree (-55) (131) 66 120 6 false (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) 
def t_m55_66_120_0ll : CertTree := (B 0 102 (P 0x46) (P 0x3a))
theorem ct_m55_66_120_0ll : v_m55_66_120_0 24 0x1000000009001040000000000000000 0x1000248009201040000000000000000 0x104004000208008000000000 0x104004000208008000000000 [(0x100004000200008000000000,0x4000000008000000000000)] t_m55_66_120_0ll = true := by rfl
def t_m55_66_120_0lr : CertTree := (P 0x40)
theorem ct_m55_66_120_0lr : v_m55_66_120_0 24 0x1000000008001040000000000000000 0x1000248008201040000000000000000 0x104004000208008000000000 0x104004000208008000000000 [(0x100004000200008000000000,0x4000000008000000000000)] t_m55_66_120_0lr = true := by rfl
def t_m55_66_120_0l : CertTree := (B 0x518757544e4b483c393330 84 t_m55_66_120_0ll t_m55_66_120_0lr)
theorem ct_m55_66_120_0l : v_m55_66_120_0 25 0x1000000008001040000000000000000 0x1000248009201040000000000000000 0x20110c324800a4c908904000000 0x201104000000000008904000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)] t_m55_66_120_0l = true :=
  verifyTree_B (Pr1 := 0x1000000008001040000000000000000) (Pc1 := 0x1000248009201040000000000000000) (rem1 := 0x1104324800a4c908800000000) (m1 := 0x1104000000000008800000000) (c1 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0)]) (r2 := 0x104004000208008000000000) (m2 := 0x104004000208008000000000) (c2 := [(0x100004000200008000000000,0x4000000008000000000000)]) rfl rfl rfl ct_m55_66_120_0ll ct_m55_66_120_0lr
def t_m55_66_120_0rl : CertTree := (P 0x438757544e4b483c393330)
theorem ct_m55_66_120_0rl : v_m55_66_120_0 24 0x1000200000001040000000000000000 0x1000248001201040000000000000000 0x20110c324800a4c908904000000 0x201104000000000008904000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)] t_m55_66_120_0rl = true :=
  verifyTree_P (Pr1 := 0x1000200000001040000000000000000) (Pc1 := 0x1000248001201040000000000000000) (rem1 := 0x110c324800a48908800000000) (m1 := 0x1104000000000008800000000) (c1 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m55_66_120_0rrl : CertTree := (B 0x544b433c3330 99 (P 0x4e4837) (P 0x847e5a4f48))
theorem ct_m55_66_120_0rrl : v_m55_66_120_0 23 0x1000000000201040000000000000000 0x1000048001201040000000000000000 0x20110c324800a4c908904000000 0x201104000000000008904000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)] t_m55_66_120_0rrl = true := by rfl
def t_m55_66_120_0rrrl : CertTree := (P 0x544f4b483d3c3630)
theorem ct_m55_66_120_0rrrl : v_m55_66_120_0 22 0x1000008000001040000000000000000 0x1000048001001040000000000000000 0x20010c124000a4c908104000000 0x200104020000040008104000000 [(0x20000040000000000000,0),(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)] t_m55_66_120_0rrrl = true :=
  verifyTree_P (Pr1 := 0x1000008000001040000000000000000) (Pc1 := 0x1000048001001040000000000000000) (rem1 := 0x20010c124000a4c808104000000) (m1 := 0x200104020000040008104000000) (c1 := [(0x20000040000000000000,0),(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m55_66_120_0rrrrll : CertTree := (P 0x705d57514c46452d)
theorem ct_m55_66_120_0rrrrll : v_m55_66_120_0 20 0x1000040001001040000000000000000 0x1000040001001040000000000000000 0x20010c10400020c108104000000 0x200104004000000008104000000 [(0x100004000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)] t_m55_66_120_0rrrrll = true :=
  verifyTree_P (Pr1 := 0x1000040001001040000000000000000) (Pc1 := 0x1000040001001040000000000000000) (rem1 := 0x20010c10400020c108104000000) (m1 := 0x200104004000000008104000000) (c1 := [(0x100004000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m55_66_120_0rrrrlr : CertTree := (P 0x5d514b46453f33)
theorem ct_m55_66_120_0rrrrlr : v_m55_66_120_0 20 0x1000000001001040000000000000000 0x1000000001001040000000000000000 0x20010c10400020c108104000000 0x200104004000000008104000000 [(0x100004000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)] t_m55_66_120_0rrrrlr = true :=
  verifyTree_P (Pr1 := 0x1000000001001040000000000000000) (Pc1 := 0x1000000001001040000000000000000) (rem1 := 0x20010c10400020c108104000000) (m1 := 0x200104004000000008104000000) (c1 := [(0x100004000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m55_66_120_0rrrrl : CertTree := (B 0x40 102 t_m55_66_120_0rrrrll t_m55_66_120_0rrrrlr)
theorem ct_m55_66_120_0rrrrl : v_m55_66_120_0 21 0x1000000001001040000000000000000 0x1000040001001040000000000000000 0x20010c10400020c108104000000 0x200104000000000008104000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)] t_m55_66_120_0rrrrl = true :=
  verifyTree_B (Pr1 := 0x1000000001001040000000000000000) (Pc1 := 0x1000040001001040000000000000000) (rem1 := 0x20010c10400020c108104000000) (m1 := 0x200104000000000008104000000) (c1 := [(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) (r2 := 0x20010c10400020c108104000000) (m2 := 0x200104004000000008104000000) (c2 := [(0x100004000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) rfl rfl rfl ct_m55_66_120_0rrrrll ct_m55_66_120_0rrrrlr
def t_m55_66_120_0rrrrrl : CertTree := (P 0x4c463f332d)
theorem ct_m55_66_120_0rrrrrl : v_m55_66_120_0 20 0x1000040000001040000000000000000 0x1000040000001040000000000000000 0x20010c10000020c008104000000 0x200104000000200008104000000 [(0x200000000000200000104000000,0),(0x100000000000008000000000,0x4000000000000000000000)] t_m55_66_120_0rrrrrl = true := by rfl
def t_m55_66_120_0rrrrrr : CertTree := (K 0x57513a332d)
theorem ct_m55_66_120_0rrrrrr : v_m55_66_120_0 20 0x1000000000001040000000000000000 0x1000000000001040000000000000000 0x20010c10000020c008104000000 0x200104000000200008104000000 [(0x200000000000200000104000000,0),(0x100000000000008000000000,0x4000000000000000000000)] t_m55_66_120_0rrrrrr = true :=
  verifyTree_K (Pr1 := 0x1000000000001040000000000000000) (Pc1 := 0x1000000000001040000000000000000) (rem1 := 0x20010c10000020c008104000000) (m1 := 0x200104000000200008104000000) (c1 := [(0x200000000000200000104000000,0),(0x100000000000008000000000,0x4000000000000000000000)]) (r2 := 0x200000100000208000104000000) (m2 := 0x200000100000208000104000000) (c2 := [(0x200000100000208000104000000,0)]) rfl rfl rfl
def t_m55_66_120_0rrrrr : CertTree := (B 0x5d4b40 102 t_m55_66_120_0rrrrrl t_m55_66_120_0rrrrrr)
theorem ct_m55_66_120_0rrrrr : v_m55_66_120_0 21 0x1000000000001040000000000000000 0x1000040000001040000000000000000 0x20010c10400020c108104000000 0x200104000000000008104000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)] t_m55_66_120_0rrrrr = true :=
  verifyTree_B (Pr1 := 0x1000000000001040000000000000000) (Pc1 := 0x1000040000001040000000000000000) (rem1 := 0x20010c10400020c108104000000) (m1 := 0x200104000000000008104000000) (c1 := [(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) (r2 := 0x20010c10000020c008104000000) (m2 := 0x200104000000200008104000000) (c2 := [(0x200000000000200000104000000,0),(0x100000000000008000000000,0x4000000000000000000000)]) rfl rfl rfl ct_m55_66_120_0rrrrrl ct_m55_66_120_0rrrrrr
def t_m55_66_120_0rrrr : CertTree := (B 0x3d3c30 84 t_m55_66_120_0rrrrl t_m55_66_120_0rrrrr)
theorem ct_m55_66_120_0rrrr : v_m55_66_120_0 22 0x1000000000001040000000000000000 0x1000040001001040000000000000000 0x20010c124000a4c908104000000 0x200104020000040008104000000 [(0x20000040000000000000,0),(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)] t_m55_66_120_0rrrr = true :=
  verifyTree_B (Pr1 := 0x1000000000001040000000000000000) (Pc1 := 0x1000040001001040000000000000000) (rem1 := 0x20010c124000a4c908104000000) (m1 := 0x200104020000040008104000000) (c1 := [(0x20000040000000000000,0),(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) (r2 := 0x20010c10400020c108104000000) (m2 := 0x200104000000000008104000000) (c2 := [(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) rfl rfl rfl ct_m55_66_120_0rrrrl ct_m55_66_120_0rrrrr
def t_m55_66_120_0rrr : CertTree := (B 0x4339372a 99 t_m55_66_120_0rrrl t_m55_66_120_0rrrr)
theorem ct_m55_66_120_0rrr : v_m55_66_120_0 23 0x1000000000001040000000000000000 0x1000048001001040000000000000000 0x20110c324800a4c908904000000 0x201104000000000008904000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)] t_m55_66_120_0rrr = true :=
  verifyTree_B (Pr1 := 0x1000000000001040000000000000000) (Pc1 := 0x1000048001001040000000000000000) (rem1 := 0x20110c324800a4c908904000000) (m1 := 0x201104000000000008904000000) (c1 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)]) (r2 := 0x20010c124000a4c908104000000) (m2 := 0x200104020000040008104000000) (c2 := [(0x20000040000000000000,0),(0x100000000000008000000000,0x4000000000000000000000),(0x200000000000000000104000000,0)]) rfl rfl rfl ct_m55_66_120_0rrrl ct_m55_66_120_0rrrr
def t_m55_66_120_0rr : CertTree := (B 0 81 t_m55_66_120_0rrl t_m55_66_120_0rrr)
theorem ct_m55_66_120_0rr : v_m55_66_120_0 24 0x1000000000001040000000000000000 0x1000048001201040000000000000000 0x20110c324800a4c908904000000 0x201104000000000008904000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)] t_m55_66_120_0rr = true :=
  verifyTree_B (Pr1 := 0x1000000000001040000000000000000) (Pc1 := 0x1000048001201040000000000000000) (rem1 := 0x20110c324800a4c908904000000) (m1 := 0x201104000000000008904000000) (c1 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)]) (r2 := 0x20110c324800a4c908904000000) (m2 := 0x201104000000000008904000000) (c2 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)]) rfl rfl rfl ct_m55_66_120_0rrl ct_m55_66_120_0rrr
def t_m55_66_120_0r : CertTree := (B 0 105 t_m55_66_120_0rl t_m55_66_120_0rr)
theorem ct_m55_66_120_0r : v_m55_66_120_0 25 0x1000000000001040000000000000000 0x1000248001201040000000000000000 0x20110c324800a4c908904000000 0x201104000000000008904000000 [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)] t_m55_66_120_0r = true :=
  verifyTree_B (Pr1 := 0x1000000000001040000000000000000) (Pc1 := 0x1000248001201040000000000000000) (rem1 := 0x20110c324800a4c908904000000) (m1 := 0x201104000000000008904000000) (c1 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)]) (r2 := 0x20110c324800a4c908904000000) (m2 := 0x201104000000000008904000000) (c2 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)]) rfl rfl rfl ct_m55_66_120_0rl ct_m55_66_120_0rr
def t_m55_66_120_0 : CertTree := (B 0x2e282524 87 t_m55_66_120_0l t_m55_66_120_0r)
theorem ct_m55_66_120_0 : v_m55_66_120_0 26 0x1000000000001040000000000000000 0x1000248009201040000000000000000 0x20190c324800a4c908904000000 0x200000000000000000104000000 [(0x200000000000000000104000000,0)] t_m55_66_120_0 = true :=
  verifyTree_B (Pr1 := 0x1000000000001040000000000000000) (Pc1 := 0x1000248009201040000000000000000) (rem1 := 0x20190c324800a4c908904000000) (m1 := 0x200000000000000000104000000) (c1 := [(0x200000000000000000104000000,0)]) (r2 := 0x20110c324800a4c908904000000) (m2 := 0x201104000000000008904000000) (c2 := [(0x100000000000008000000000,0x4000000000000000000000),(0x1000000000000000800000000,0),(0x200000000000000000104000000,0)]) rfl rfl rfl ct_m55_66_120_0l ct_m55_66_120_0r
theorem ct_m55_66_120_0_k : checkOneKTree (-55) (131) 66 120 0x1000248009201040000000000000000 0x1000000000000040000000000000000 0x304a0190c325800a4c908964224000 72 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_66_120_0 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000000000001040000000000000000) (Pc2 := 0x1000248009201040000000000000000) (r2 := 0x304a0190c324800a4c908964204000) (m2 := 0) (c2 := []) (r3 := 0x20190c324800a4c908904000000) (m3 := 0x200000000000000000104000000) (c3 := [(0x200000000000000000104000000,0)]) rfl rfl rfl ct_m55_66_120_0
def t_m55_66_120_1 : CertTree := (B 0x87432e2d251f 87 (B 0x6c5a5854468b8855523f3c 99 (B 0 102 (B 0 84 (P 0x3a) (K 0)) (P 0x49)) (P 0x3d)) (B 0x67575552 99 (P 0x48463d3c2b) (P 0x6c5a5851453d24)))
theorem ct_m55_66_120_1 : checkOneKTree (-55) (131) 66 120 0x1000248009201040000000000000000 0x1000000000000040000000000000000 0x304a0190c325800a4c908964224000 81 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_66_120_1 = true := by rfl
def t_m55_66_120_2 : CertTree := (B 0x2e 81 (B 0x887357543f3c342d25 87 (B 0x814b 99 (P 0x3d) (P 0x2b)) (B 0 99 (K 0x615d5855514f4c3d2b) (P 0x4f4c4b24))) (B 0x88815a57554b463f3425 87 (B 0x483c362d 99 (P 0x3d37) (P 0x2b)) (B 0x857352 99 (P 0x302b) (X 0x58514e4c493c37 LeafCert.inExtraK0))))
theorem ct_m55_66_120_2 : checkOneKTree (-55) (131) 66 120 0x1000248009201040000000000000000 0x1000000000000040000000000000000 0x304a0190c325800a4c908964224000 84 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_66_120_2 = true := by rfl
private abbrev v_m55_66_120_3 := verifyTree (-55) (131) 66 120 21 false (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) 
def t_m55_66_120_3l : CertTree := (P 0x736954513a302d)
theorem ct_m55_66_120_3l : v_m55_66_120_3 25 0x1000000009000040000000000000000 0x1000240009200040000000000000000 0x200200100325800a4c908804004000 0x200200100100800008808804004000 [(0x100000008800000000000,0),(0x800000000000000000,0x100000000000008000000000),(0x200000000000000000000800004000,0),(0x200000000000000000004000000,0)] t_m55_66_120_3l = true :=
  verifyTree_P (Pr1 := 0x1000040009000040000000000000000) (Pc1 := 0x1000240009200040000000000000000) (rem1 := 0x200200100225800a44108804004000) (m1 := 0x200200100000800000008804004000) (c1 := [(0x800000000000000000,0x100000000000008000000000),(0x200000000000000000000800004000,0),(0x200000000000000000004000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m55_66_120_3rl : CertTree := D
theorem ct_m55_66_120_3rl : v_m55_66_120_3 24 0x1000000008200040000000000000000 0x1000200008200040000000000000000 0x200000101000008800004000000 0x200000101000008800004000000 [(0x200000101000008800004000000,0)] t_m55_66_120_3rl = true := by rfl
def t_m55_66_120_3rr : CertTree := (K 0)
theorem ct_m55_66_120_3rr : v_m55_66_120_3 24 0x1000000008000040000000000000000 0x1000200008000040000000000000000 0x200000101000008800004000000 0x200000101000008800004000000 [(0x200000101000008800004000000,0)] t_m55_66_120_3rr = true := by rfl
def t_m55_66_120_3r : CertTree := (B 0x4f4c887f52514e48453a2d 81 t_m55_66_120_3rl t_m55_66_120_3rr)
theorem ct_m55_66_120_3r : v_m55_66_120_3 25 0x1000000008000040000000000000000 0x1000240008200040000000000000000 0x200200100325800a4c908804004000 0x200200100100800008808804004000 [(0x100000008800000000000,0),(0x800000000000000000,0x100000000000008000000000),(0x200000000000000000000800004000,0),(0x200000000000000000004000000,0)] t_m55_66_120_3r = true :=
  verifyTree_B (Pr1 := 0x1000000008000040000000000000000) (Pc1 := 0x1000200008200040000000000000000) (rem1 := 0x200200100325800a4c908804004000) (m1 := 0x200200100100800008808804004000) (c1 := [(0x100000008800000000000,0),(0x800000000000000000,0x100000000000008000000000),(0x200000000000000000000800004000,0),(0x200000000000000000004000000,0)]) (r2 := 0x200000101000008800004000000) (m2 := 0x200000101000008800004000000) (c2 := [(0x200000101000008800004000000,0)]) rfl rfl rfl ct_m55_66_120_3rl ct_m55_66_120_3rr
def t_m55_66_120_3 : CertTree := (B 0x349693553d392e2b 84 t_m55_66_120_3l t_m55_66_120_3r)
theorem ct_m55_66_120_3 : v_m55_66_120_3 26 0x1000000008000040000000000000000 0x1000240009200040000000000000000 0x204201904325800a4c908804204000 0x204200000000000000000004204000 [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)] t_m55_66_120_3 = true :=
  verifyTree_B (Pr1 := 0x1000000008000040000000000000000) (Pc1 := 0x1000240009200040000000000000000) (rem1 := 0x204201904325800a4c908804204000) (m1 := 0x204200000000000000000004204000) (c1 := [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) (r2 := 0x200200100325800a4c908804004000) (m2 := 0x200200100100800008808804004000) (c2 := [(0x100000008800000000000,0),(0x800000000000000000,0x100000000000008000000000),(0x200000000000000000000800004000,0),(0x200000000000000000004000000,0)]) rfl rfl rfl ct_m55_66_120_3l ct_m55_66_120_3r
theorem ct_m55_66_120_3_k : checkOneKTree (-55) (131) 66 120 0x1000248009201040000000000000000 0x1000000000000040000000000000000 0x304a0190c325800a4c908964224000 87 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) false t_m55_66_120_3 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000000008000040000000000000000) (Pc2 := 0x1000240009200040000000000000000) (r2 := 0x304a01904325800a4c908864224000) (m2 := 0) (c2 := []) (r3 := 0x204201904325800a4c908804204000) (m3 := 0x204200000000000000000004204000) (c3 := [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_m55_66_120_3
def t_m55_66_120_4 : CertTree := (B 0x34969355523d392e2b 84 (P 0x545148453a302d) (P 0x8b7f726f6c54514e48453a2d))
theorem ct_m55_66_120_4 : checkOneKTree (-55) (131) 66 120 0x1000248009201040000000000000000 0x1000000000000040000000000000000 0x304a0190c325800a4c908964224000 99 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_66_120_4 = true := by rfl
def t_m55_66_120_5 : CertTree := (B 0x3f2e 81 (B 0x73573c342d25 99 (B 0x814b3936 87 (P 0x3d) (P 0x2b)) (B 0x815a4b36 87 (P 0x2b) (P 0x4f4e4c49))) (B 0x8881574b463425 99 (B 0x3c362d 87 (P 0x725b4e4c4837) (P 0x302b)) (B 0x484536 87 (P 0x302b) (X 0x58514e4c493c37 LeafCert.inExtraK0))))
theorem ct_m55_66_120_5 : checkOneKTree (-55) (131) 66 120 0x1000248009201040000000000000000 0x1000000000000040000000000000000 0x304a0190c325800a4c908964224000 102 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_66_120_5 = true := by rfl
def t_m55_66_120_6 : CertTree := (B 0x5543342e251f 99 (B 0x5754463c2d 87 (B 0x706c5a33 84 (B 0x37 102 (P 0x3d3a28) (X 0 (LeafCert.neither [57,21] [(39,[(-81,1)])] [57,21] [[(39,1),(57,1),(59,1),(72,1),(77,1),(92,1)],[(21,1),(39,1),(54,1),(77,1),(95,1),(110,1)]] 0x100021000a00008000000000 1 [(-81,-4)]))) (B 0 102 (P 0x5b4e4c49) (P 0x3d3a28))) (B 0x97933d39372b 84 D (P 0x4536))) (B 0x583c8e5446 87 (P 0x483d39372b) (B 0x57523d24 102 (P 0x5b5a5130) (B 0x4b93815a4f3730 84 D (P 0x33)))))
theorem ct_m55_66_120_6 : checkOneKTree (-55) (131) 66 120 0x1000248009201040000000000000000 0x1000000000000040000000000000000 0x304a0190c325800a4c908964224000 105 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) true t_m55_66_120_6 = true := by rfl
def hp1Cert_m55_66_120 : List CertTree := [t_m55_66_120_0,t_m55_66_120_1,t_m55_66_120_2,t_m55_66_120_3,t_m55_66_120_4,t_m55_66_120_5,t_m55_66_120_6]

theorem checkHp1_m55_66_120 : checkKAll (-55) (131) 66 120 (Nat.land 0x1000248009201041200000000000000 (rangeMask 66 120)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 120)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_66_120 = true := by
  have hPc : (Nat.land 0x1000248009201041200000000000000 (rangeMask 66 120)) = 0x1000248009201040000000000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 120)) = 0x1000000000000040000000000000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 120)) (-55))))) = 0x304a0190c325800a4c908964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m55_66_120
  refine checkKAll_of_dirs (cs1 := [t_m55_66_120_4,t_m55_66_120_5,t_m55_66_120_6]) (aBits := [72,81,84,87]) (bBits := [99,102,105]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m55_66_120_0_k ?_; refine checkKDirList_cons_tree ct_m55_66_120_1 ?_; refine checkKDirList_cons_tree ct_m55_66_120_2 ?_; refine checkKDirList_cons_tree ct_m55_66_120_3_k ?_; rfl
  · refine checkKDirList_cons_tree ct_m55_66_120_4 ?_; refine checkKDirList_cons_tree ct_m55_66_120_5 ?_; refine checkKDirList_cons_tree ct_m55_66_120_6 ?_; rfl

def hp0Cert_m55_66 : List (List CertTree) := [hp1Cert_m55_66_84,hp1Cert_m55_66_87,hp1Cert_m55_66_99,hp1Cert_m55_66_102,hp1Cert_m55_66_105,hp1Cert_m55_66_120]

theorem checkHp0_m55_66 : checkHp0Cert (-55) 0x1000248009201041200000000000000 66 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [72,81,84,87,99,102,105,120] hp0Cert_m55_66 = true := by
  unfold hp0Cert_m55_66
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_66_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_66_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_66_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_66_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_66_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_66_120 ?_
  rfl

def hp1Cert_m55_72_84 : List CertTree :=
[(P 0x645d5a5852514f4c4b4948464540)]

theorem checkHp1_m55_72_84 : checkKAll (-55) (101) 72 84 (Nat.land 0x1000248009201041200000000000000 (rangeMask 72 84)) (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 84)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_72_84 = true := by rfl

def hp1Cert_m55_72_87 : List CertTree :=
[(B 0x55514e4845 81 (P 0x585746) (P 0x5857524f4c49))]

theorem checkHp1_m55_72_87 : checkKAll (-55) (104) 72 87 (Nat.land 0x1000248009201041200000000000000 (rangeMask 72 87)) (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 87)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 87)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_72_87 = true := by rfl

def hp1Cert_m55_72_99 : List CertTree :=
[(B 0x5a4e4b3c2e2b 87 (B 0x52484539 84 (X 0x5554463a (LeafCert.neitherK0 [(86,[(-69,-1),(-60,-1),(-57,-1),(-54,2),(-48,3),(-45,-2)]),(74,[(-69,1),(-60,1),(-54,-1),(-48,-2),(-45,1)]),(59,[(-69,2),(-60,2),(-54,2),(-42,-2),(-40,-1)]),(39,[(-69,1),(-60,1)]),(21,[(-60,1),(-48,-1)]),(50,[(-54,-1),(-42,1)]),(30,[(-60,-1)]),(51,[(-54,1)])])) (P 0x5755544c46434037)) (B 0x755552 84 (P 0x5d5857544c494845434037362d) (X 0x574c494845434036 (LeafCert.inExtraNotLoss 0 1 [(-69,-5),(-60,1),(-42,4),(-40,1),(-33,-4)])))),(K 0x726f6c605d585755514543),(K 0x6c5d5b575554524c4543)]

theorem checkHp1_m55_72_99 : checkKAll (-55) (116) 72 99 (Nat.land 0x1000248009201041200000000000000 (rangeMask 72 99)) (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 99)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_72_99 = true := by rfl

def hp1Cert_m55_72_102 : List CertTree :=
[(B 0x4b43403d3c3a34312e2b281f 84 (P 0x5754514e4846452d27) (B 0x54524e917c5a4f4c484645363321 87 D (K 0))),(B 0x514f4c4b48464543403d3a393634312e27 87 D (K 0x5549)),(B 0x4e403d3a391b 81 (P 0x5a575451484543) (B 0x4f43 84 (B 0x57544846453f 87 (P 0x4c) (X 0 LeafCert.inExtraK0)) (B 0x5546 87 (P 0x4845) (K 0x4c494845))))]

theorem checkHp1_m55_72_102 : checkKAll (-55) (119) 72 102 (Nat.land 0x1000248009201041200000000000000 (rangeMask 72 102)) (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 102)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 102)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_72_102 = true := by rfl

def hp1Cert_m55_72_105 : List CertTree :=
[(B 0x5a3c37342e2d2b251f 84 (B 0x544b483f3a 87 (P 0x4f4c403d) (X 0x574f4c49403d LeafCert.inExtraK0)) D),(P 0x605d5a544b48463f3c),(B 0x4e342e2b251f1c 84 (B 0x3a 87 (P 0x4f725d58575554514b48403f392724) (B 0x54695545403f3c393624 81 (P 0x58514f4b493d37) (P 0x514b463d3733))) (B 0x5d54514b483f3a393621 87 (B 0x5857785540 81 (P 0x3d) (P 0x37)) (P 0x55494340))),(B 0x4643403d3a3734312e 81 (B 0x54514b48 99 (P 0x57) (P 0x49)) (B 0x5a4b 99 (P 0x514e4c4930) (P 0x6d5d4c30)))]

theorem checkHp1_m55_72_105 : checkKAll (-55) (122) 72 105 (Nat.land 0x1000248009201041200000000000000 (rangeMask 72 105)) (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 105)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 105)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_72_105 = true := by rfl

def hp1Cert_m55_72_120 : List CertTree :=
[(B 0x2a2421 105 (B 0x4e4b483c33302d 84 (B 0x542b22 87 (B 0x5b7857402e 99 (P 0x4f46) (P 0x34)) (P 0x786a5b5740372e)) (B 0x54 87 (P 0x8d78574037) (P 0x402e2b25))) (B 0x4b 87 (B 0x4e483c33302e2d25 102 (P 0x31) (P 0x5d5b5a575452)) (B 0x302e 84 (B 0x5740372d2b22 99 (P 0x6f6c544e483f3c33) (P 0x5b4f4e483f3c3634)) (B 0x57372d 102 (P 0x877f7875725b524c48453f) (B 0x785b4c28 99 (P 0x4e483d3634312b) (P 0x514f4e48463d3c3a2b)))))),(B 0x39372d 99 (B 0x54514e4b483f3c3330 102 (P 0x31) (B 0 87 (P 0x786c5d583a) (B 0x875d583a 105 (P 0x40) (P 0x2e)))) (B 0x4834 105 (B 0x5d54514f4e4b3c3330 87 (P 0x2e) (P 0x3a)) (P 0x8b7c7667574f4b3c))),(P 0x4b48403c39373330),(P 0x645d58514f4e4b3d3c39373631),(B 0x6964635d5a54514e4b887f48453f392d2a 87 (P 0x37) (P 0x4c49)),(P 0x4b48403c39373330)]

theorem checkHp1_m55_72_120 : checkKAll (-55) (137) 72 120 (Nat.land 0x1000248009201041200000000000000 (rangeMask 72 120)) (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 120)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 120)) (-55))))) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) hp1Cert_m55_72_120 = true := by rfl

def hp0Cert_m55_72 : List (List CertTree) := [hp1Cert_m55_72_84,hp1Cert_m55_72_87,hp1Cert_m55_72_99,hp1Cert_m55_72_102,hp1Cert_m55_72_105,hp1Cert_m55_72_120]

theorem checkHp0_m55_72 : checkHp0Cert (-55) 0x1000248009201041200000000000000 72 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [81,84,87,99,102,105,120] hp0Cert_m55_72 = true := by
  unfold hp0Cert_m55_72
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_72_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_72_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_72_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_72_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_72_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m55_72_120 ?_
  rfl

def hp0Cert_m55_81 : List (List CertTree) :=
[[],[],[(B 0x5d5a5754514b4846453c39 87 (P 0x524f4c4340) (P 0x3a)),(P 0x5d5b5a575552514f4c4b4846453f3d3a)],[(B 0x4e4b46433f3d3c3a3734312b2a2825 87 (P 0x555452514f2d24) (P 0x5a5852514f48453024)),(P 0x555452514e2d2a2825),(B 0x4e4b46433d3c3a3734312b2a282725 87 (P 0x58555452514f2d) (P 0x5a5852514f3924))],[(B 0x5a54483f3c2825 87 (B 0x518870524e40362e 99 (P 0x5b4c492b) (P 0x4f4c493d3a34)) (B 0x524340342e 99 (P 0x6f6c5b5857554e4b3d333024) (P 0x58514f4e4c4b49393733302b))),(B 0x574b3f 84 (P 0x5554524f40) D),(B 0x574b433f 84 (P 0x5a55524f40) (P 0x6a5d5b5a55524f4c46)),(B 0x433d8481544e48403f3c34312d2825 87 (B 0x5a52514b3936 99 (P 0x5b4c49) (P 0x554f4c49)) (B 0x5a575133 99 (P 0x4f4c4b4927) (P 0x584c4b4924)))],[(B 0x544e4b48403f3c 87 (B 0x81513d 99 (B 0x4f 105 (B 0 102 (P 0x46) (X 0 LeafCert.inExtraK0)) (P 0x43)) (P 0x554f)) (B 0x513a 105 (B 0x4643 99 (B 0 102 (K 0) (P 0x49)) (P 0x4f)) (B 0x5a 99 (B 0x4c 102 (P 0x46) (X 0 LeafCert.inExtraK0)) (P 0x584c)))),(B 0x543d3a37342e2b2a2825 105 (B 0x51785a574e4b483c2d 99 (B 0 102 (K 0) (P 0x46)) (P 0x4f)) (B 0x51785a574e4b483f3c2d 99 (B 0 102 (P 0x52) (P 0x49)) (P 0x4f))),(K 0x5b5a5755514e4c4b484645433d3c3a373431),(P 0x52514e4c4b484645433d3c),(P 0x6a5a54524f48403c36342e)]]

theorem checkHp0_m55_81 : checkHp0Cert (-55) 0x1000248009201041200000000000000 81 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [84,87,99,102,105,120] hp0Cert_m55_81 = true := by rfl

def hp0Cert_m55_84 : List (List CertTree) :=
[[],[(K 0x5d5b5857555452514e4933302e2d2b2827)],[(P 0x5857555452514f4e3331302e2d2b28),(K 0x8175605d5a58575554514f4e4845403f3d3937363331302d27)],[(B 0x5d5a5452514e4b4543403f3c 99 (X 0x554f4c LeafCert.inExtraK0) (P 0x3d)),(B 0x4e4b46 87 (P 0x55545251) (P 0x57555452514f4c49)),(B 0x5d5a5752514e4b4543403f3c 99 (P 0x3d) (P 0x4f4c4946))],[(B 0x814843403d373634332e2d2524 99 (P 0x4f4e4b453c) (B 0x4e7f6a544f45 105 (B 0x46 102 (P 0x4c) (X 0 LeafCert.inExtraK0)) (P 0x5846))),(P 0x5452514f4e4b4643403f3d3c3634),(B 0x4c8481574f4e4b464543403f3d3c3634 102 D (P 0x51))]]

theorem checkHp0_m55_84 : checkHp0Cert (-55) 0x1000248009201041200000000000000 84 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [87,99,102,105,120] hp0Cert_m55_84 = true := by rfl

def hp0Cert_m55_87 : List (List CertTree) :=
[[],[(K 0x665d58575452514f4e4948464543)],[(P 0x5b5a58575552514c4b312e2d),(B 0x695a5754514b48 99 (P 0x5d4f) (P 0x584f))],[(B 0x54514f4c4946433d3c3a393734 102 (P 0x3f) (P 0x45)),(P 0x4e4c4b3634),(P 0x4e4c4b)]]

theorem checkHp0_m55_87 : checkHp0Cert (-55) 0x1000248009201041200000000000000 87 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [99,102,105,120] hp0Cert_m55_87 = true := by rfl

def hp0Cert_m55_99 : List (List CertTree) :=
[[],[],[(B 0x52514e4b4845433f3c 105 (P 0x54403d) (P 0x55544f4c463d)),(P 0x55545251)]]

theorem checkHp0_m55_99 : checkHp0Cert (-55) 0x1000248009201041200000000000000 99 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [102,105,120] hp0Cert_m55_99 = true := by rfl

def hp0Cert_m55_102 : List (List CertTree) :=
[[],[(P 0x57555452514f4e4c4643403d3c3a)]]

theorem checkHp0_m55_102 : checkHp0Cert (-55) 0x1000248009201041200000000000000 102 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [105,120] hp0Cert_m55_102 = true := by rfl

def hp0Cert_m55_105 : List (List CertTree) :=
[[]]

theorem checkHp0_m55_105 : checkHp0Cert (-55) 0x1000248009201041200000000000000 105 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [120] hp0Cert_m55_105 = true := by rfl

def hp0Cert_m55_120 : List (List CertTree) :=
[]

theorem checkHp0_m55_120 : checkHp0Cert (-55) 0x1000248009201041200000000000000 120 (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) [] hp0Cert_m55_120 = true := by rfl

def treeCert_m55 : List (List (List CertTree)) := [hp0Cert_m55_57,hp0Cert_m55_60,hp0Cert_m55_66,hp0Cert_m55_72,hp0Cert_m55_81,hp0Cert_m55_84,hp0Cert_m55_87,hp0Cert_m55_99,hp0Cert_m55_102,hp0Cert_m55_105,hp0Cert_m55_120]

theorem checkTree_m55 : checkForSCert (-55) (inExtraK0 (-55)) (inExtra (-55)) (inLoss (-55)) treeCert_m55 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-55 : Int))) = 0x1000248009201041200000000000000 := by rfl
  have hA : (Nat.land 0x1000248009201041200000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1000248009201041200000000000000 = [57,60,66,72,81,84,87,99,102,105,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m55
  refine checkForSCertLoop_cons checkHp0_m55_57 ?_
  refine checkForSCertLoop_cons checkHp0_m55_60 ?_
  refine checkForSCertLoop_cons checkHp0_m55_66 ?_
  refine checkForSCertLoop_cons checkHp0_m55_72 ?_
  refine checkForSCertLoop_cons checkHp0_m55_81 ?_
  refine checkForSCertLoop_cons checkHp0_m55_84 ?_
  refine checkForSCertLoop_cons checkHp0_m55_87 ?_
  refine checkForSCertLoop_cons checkHp0_m55_99 ?_
  refine checkForSCertLoop_cons checkHp0_m55_102 ?_
  refine checkForSCertLoop_cons checkHp0_m55_105 ?_
  refine checkForSCertLoop_cons checkHp0_m55_120 ?_
  rfl

def hp0Cert_m54_59 : List (List CertTree) :=
[[(B 0x588274705d5b54534e4d4b4946453f3c3736312e 71 (P 0x52) (P 0x51)),(K 0x58544d4b4845423f3d3c3a3634),(P 0x5751504f3e3d)],[(P 0x4d4a453f3d3837)],[(B 0x5856524e453f3d3c373634 71 (P 0x39) (P 0x55)),(B 0x49453c3a3634302e2d 86 (P 0x5d595854523931) (P 0x403931)),(K 0x51504c484645423f3d3c3634),(P 0x393634)],[(B 0x53443635282722201f 86 (P 0x49403d3b3a392e2b) (B 0x5952403d3a3834312b 84 (B 0x3b29 80 (P 0x37) (B 0 105 (P 0x30) (K 0))) D)),(B 0x615d5a584b3c352d2827 84 (P 0x3b3837332e2c29) D),(B 0x4d4a47423c3b332e2d2c 86 D (K 0)),(P 0x53443f3e3c3b36302e2d28272221201f)],[(B 0x827f5d4e4b453631302e282725 71 (P 0x392a) (B 0x6a58 86 (P 0x39) (P 0x55))),(P 0x4b4842403a3936),(P 0x6a67615d4b4947453d36),(P 0x42413d3a),(P 0x413d),(B 0x56514d4b453c3631302e 84 (P 0x5250) (P 0x6a5737)),(P 0x5a534b3b363531302e29282724222120)]]

theorem checkHp0_m54_59 : checkHp0Cert (-54) 0x1800200005100820800000000000000 59 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [65,71,80,84,86,105,119,120] hp0Cert_m54_59 = true := by rfl

def hp0Cert_m54_65 : List (List CertTree) :=
[[(P 0x4f4e4c4b49),(P 0x4a4946453e3c3a)],[],[(B 0x736c59524e3f3a393734 80 (P 0x4c4b) (P 0x5b583c)),(P 0x5a5852504e4b49473f3d),(P 0x48)],[(B 0x4e2d282524 84 (P 0x4d4a474541403b) (B 0x8882595754402e 86 (P 0x514f4939) (B 0x524f39 80 D (B 0x5b49 105 D (P 0x4c332a))))),(B 0x8280715d5a584e3e34302e2d2825211f 84 (P 0x3b3722) (P 0x504c484237)),(P 0x4e4d4a4741403b3a34),(B 0x7f735c595652514f4e4a483a393431302d2b28 80 D (K 0)),(P 0x7a5b588f828073715d5a4e3e34302e2825211f)]]

theorem checkHp0_m54_65 : checkHp0Cert (-54) 0x1800200005100820800000000000000 65 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [71,80,84,86,105,119,120] hp0Cert_m54_65 = true := by rfl

def hp0Cert_m54_71 : List (List CertTree) :=
[[(P 0x504f3b3a39373430)],[(B 0x575654524d4a48 80 (P 0x55) (K 0))],[(P 0x8e73705d5b5a595452504b473f3c34302d2b251f),(P 0x70675d5b5856544f4d4b49403f3c3a)],[(P 0x4f4a464440),(B 0x4a444241403f3b38353433312e2c 105 (P 0x3c) (B 0 86 (K 0x3d) (K 0x3d)))],[(B 0x825d4e473e3c342d2b2a282421 84 (P 0x4d403d372e) (B 0x8973714f403d2e 86 D (P 0x5239))),(P 0x4b4947413b3a39373433),(P 0x555141403d3c3a3937343330),(P 0x555141403d3c3a3937343330),(P 0x594e3b3a393735)]]

theorem checkHp0_m54_71 : checkHp0Cert (-54) 0x1800200005100820800000000000000 71 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [80,84,86,105,119,120] hp0Cert_m54_71 = true := by rfl

def hp0Cert_m54_80 : List (List CertTree) :=
[[],[(P 0x2c)],[(B 0x5d5b575651504f4d4b4942403f3d3c3b 86 (P 0x39) (P 0x46))],[(P 0x746f5b5344413c3b383534312e2a)],[(P 0x575652504d4a49403d3c3b3a38),(P 0x56524f4c4846403d3a3934302e2b2a2825),(P 0x5a58555251504e4c4b494846413d3a3433302e),(B 0x588074725d534e4535302a282120 84 (P 0x37) (P 0x5a493d3b38))]]

theorem checkHp0_m54_80 : checkHp0Cert (-54) 0x1800200005100820800000000000000 80 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [84,86,105,119,120] hp0Cert_m54_80 = true := by rfl

def hp0Cert_m54_84 : List (List CertTree) :=
[[],[],[(B 0x524d4c4a47464440 105 (P 0x49) (K 0)),(P 0x574d4c4a49473e3d3b38)],[(P 0x4c4b4a494847),(P 0x5a534e4b4a4741403c3b)]]

theorem checkHp0_m54_84 : checkHp0Cert (-54) 0x1800200005100820800000000000000 84 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [86,105,119,120] hp0Cert_m54_84 = true := by rfl

def hp0Cert_m54_86 : List (List CertTree) :=
[[(P 0x4d4c4b463d3c3a3937),(P 0x514c4b4a45423d3c3b3a39353431302e2d2b28)]]

theorem checkHp0_m54_86 : checkHp0Cert (-54) 0x1800200005100820800000000000000 86 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [105,119,120] hp0Cert_m54_86 = true := by rfl

def hp0Cert_m54_105 : List (List CertTree) :=
[[(P 0x45413e3c3a)]]

theorem checkHp0_m54_105 : checkHp0Cert (-54) 0x1800200005100820800000000000000 105 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [119,120] hp0Cert_m54_105 = true := by rfl

def hp0Cert_m54_119 : List (List CertTree) :=
[[]]

theorem checkHp0_m54_119 : checkHp0Cert (-54) 0x1800200005100820800000000000000 119 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [120] hp0Cert_m54_119 = true := by rfl

def hp0Cert_m54_120 : List (List CertTree) :=
[]

theorem checkHp0_m54_120 : checkHp0Cert (-54) 0x1800200005100820800000000000000 120 (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) [] hp0Cert_m54_120 = true := by rfl

def treeCert_m54 : List (List (List CertTree)) := [hp0Cert_m54_59,hp0Cert_m54_65,hp0Cert_m54_71,hp0Cert_m54_80,hp0Cert_m54_84,hp0Cert_m54_86,hp0Cert_m54_105,hp0Cert_m54_119,hp0Cert_m54_120]

theorem checkTree_m54 : checkForSCert (-54) (inExtraK0 (-54)) (inExtra (-54)) (inLoss (-54)) treeCert_m54 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-54 : Int))) = 0x1800200005100820800000000000000 := by rfl
  have hA : (Nat.land 0x1800200005100820800000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1800200005100820800000000000000 = [59,65,71,80,84,86,105,119,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m54
  refine checkForSCertLoop_cons checkHp0_m54_59 ?_
  refine checkForSCertLoop_cons checkHp0_m54_65 ?_
  refine checkForSCertLoop_cons checkHp0_m54_71 ?_
  refine checkForSCertLoop_cons checkHp0_m54_80 ?_
  refine checkForSCertLoop_cons checkHp0_m54_84 ?_
  refine checkForSCertLoop_cons checkHp0_m54_86 ?_
  refine checkForSCertLoop_cons checkHp0_m54_105 ?_
  refine checkForSCertLoop_cons checkHp0_m54_119 ?_
  refine checkForSCertLoop_cons checkHp0_m54_120 ?_
  rfl

def hp1Cert_m52_54_84 : List CertTree :=
[(P 0x514e4c4b494342403d3a39),(P 0x3c3a),(B 0x574f4c4b494342403d3a39 66 D (P 0x4e483f))]

theorem checkHp1_m52_54_84 : checkKAll (-52) (86) 54 84 (Nat.land 0x200049009200040240000000000000 (rangeMask 54 84)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_54_84 = true := by rfl

def hp1Cert_m52_54_87 : List CertTree :=
[(B 0x5b4e494840 57 (P 0x4f42) D),(B 0x7c5d4946403a 57 (P 0x3c) D),(P 0x514e)]

theorem checkHp1_m52_54_87 : checkKAll (-52) (89) 54 87 (Nat.land 0x200049009200040240000000000000 (rangeMask 54 87)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 87)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_54_87 = true := by rfl

def hp1Cert_m52_54_96 : List CertTree :=
[(B 0x34312e2b2a 87 (P 0x5b5a54766d5d4b433c39373633) (B 0x3c39372d 84 (P 0x5a4f4b817572524843) D)),(P 0x725d5b55524f49403d3c393734),(P 0x5a5854524b42403f3c3a37),(B 0x524b3c3734 84 (B 0x845d51494342 66 (P 0x3f) (P 0x36)) D)]

theorem checkHp1_m52_54_96 : checkKAll (-52) (98) 54 96 (Nat.land 0x200049009200040240000000000000 (rangeMask 54 96)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 96)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 96)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_54_96 = true := by rfl

def hp1Cert_m52_54_99 : List CertTree :=
[(B 0x312e2b2a 87 (B 0x4b39363330 66 (P 0x705d524037) (P 0x5b5754514842403f37)) (B 0x3c 66 (P 0x514b4842403f3937363330) (B 0x8a5d5452403730 81 (P 0x3d3a39) (P 0x554e4b483d39)))),(B 0x5d4e423f33302b 57 (P 0x4c48) (P 0x4c483c3a37312e)),(B 0x5d514846423f3d3a 57 (P 0x574b) (P 0x6a5a4b)),(B 0x2b 57 (B 0x57497e5d58525143423a3934 66 D (P 0x4c)) (B 0x7e433a34312e 66 (P 0x4f4c4948393330) (B 0x7c514f4c30 81 (P 0x493d) (X 0 (LeafCert.inExtraNotLoss 0x100020000000c000800000020 3 [(-70,7),(-64,-6),(-49,-6),(-48,-3),(-34,6),(-27,8)]))))),(B 0x8b3f302b 57 (P 0x5148) (P 0x514e48423c3a3734312e)),(B 0x34312e2b2a 81 (P 0x54514b48423d3c39363330) (B 0x3d 84 (P 0x3c8e8b7e7c76757370524339) (P 0x69675e5d58513c338e8873705249)))]

theorem checkHp1_m52_54_99 : checkKAll (-52) (101) 54 99 (Nat.land 0x200049009200040240000000000000 (rangeMask 54 99)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_54_99 = true := by rfl

def hp1Cert_m52_54_102 : List CertTree :=
[(B 0x3a36 96 (B 0x39 84 (P 0x4e484342) (P 0x577673645d43)) (P 0x584f4c46403d3937)),(B 0x5a3a31 57 (P 0x5d5b574f4b46403d34) (B 0x46403d34 81 (P 0x5e5d5748) (B 0x70574f48 84 (P 0x36) (B 0x42 87 D (K 0x33))))),(B 0x725d554e4846403f3a 57 (P 0x3c) (K 0)),(P 0x484643403a),(P 0x4c497852),(B 0x3a312e2b 57 (B 0x615e5b585546434037342d 81 D (P 0x39)) (B 0x52403c37342d 87 (P 0x5a4c4942) (B 0x5d5a33 81 D (B 0x39 66 (B 0x4630 84 (P 0x36) (K 0x42)) (B 0x4630 84 (P 0x36) (K 0x42)))))),(B 0x3a36 84 (P 0x43423f39) (B 0x5851 66 (P 0x5748423f3d) (B 0x493f3d 87 (P 0x40) (P 0x5a5542))))]

theorem checkHp1_m52_54_102 : checkKAll (-52) (104) 54 102 (Nat.land 0x200049009200040240000000000000 (rangeMask 54 102)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_54_102 = true := by rfl

def hp1Cert_m52_54_117 : List CertTree :=
[(B 0x4334312e2b25221f1c1b19 66 (B 0x37302a 96 (P 0x4b3f3633) (P 0x524f4c4940)) (B 0x371e 96 (P 0x58554f4c4946402a) (B 0x3c2a 102 (P 0x5d5b5854524f4c3a21) (B 0x21 99 (P 0x54514f4c493d) (P 0x54524f4c49765e2724))))),(B 0x373431 102 (P 0x4f4c403d3a) (B 0x33 81 (P 0x58574c4946) (B 0x3f 99 (B 0x483d36 84 D (P 0x51)) (B 0x4f3d36 96 (B 0x40 87 (B 0 84 (K 0) D) (P 0x55)) (P 0x4840))))),(P 0x40),(P 0x4f4c493f3d3937363431),(P 0x5b5855403d393734312e2b2a),(B 0x3d3734312e2b2a25 96 (P 0x78756d5d58524027) (P 0x6d5b58403927)),(B 0x584f4c46403d3a3734312e2b2a2522 99 (P 0x5e5b51) (P 0x5e5b24))]

theorem checkHp1_m52_54_117 : checkKAll (-52) (119) 54 117 (Nat.land 0x200049009200040240000000000000 (rangeMask 54 117)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_54_117 = true := by rfl

def hp0Cert_m52_54 : List (List CertTree) := [hp1Cert_m52_54_84,hp1Cert_m52_54_87,hp1Cert_m52_54_96,hp1Cert_m52_54_99,hp1Cert_m52_54_102,hp1Cert_m52_54_117]

theorem checkHp0_m52_54 : checkHp0Cert (-52) 0x200049009200040240000000000000 54 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [57,66,81,84,87,96,99,102,117] hp0Cert_m52_54 = true := by
  unfold hp0Cert_m52_54
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_54_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_54_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_54_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_54_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_54_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_54_117 ?_
  rfl

def hp1Cert_m52_57_84 : List CertTree :=
[(P 0x765e5b5a5755524f4b43423937363431),(P 0x5857524f4c)]

theorem checkHp1_m52_57_84 : checkKAll (-52) (89) 57 84 (Nat.land 0x200049009200040240000000000000 (rangeMask 57 84)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_57_84 = true := by rfl

def hp1Cert_m52_57_87 : List CertTree :=
[(P 0x706d6a5d5857524f4c4b4943403d3c3a373431)]

theorem checkHp1_m52_57_87 : checkKAll (-52) (92) 57 87 (Nat.land 0x200049009200040240000000000000 (rangeMask 57 87)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 87)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_57_87 = true := by rfl

def hp1Cert_m52_57_96 : List CertTree :=
[(B 0x54514b48403f3c39 84 (P 0x52433a) D),(B 0x765d4f4c408752433d3a34 66 D (P 0x5a5754513c)),(P 0x675e5d54514b48403f3c39)]

theorem checkHp1_m52_57_96 : checkKAll (-52) (101) 57 96 (Nat.land 0x200049009200040240000000000000 (rangeMask 57 96)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 96)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_57_96 = true := by rfl

def hp1Cert_m52_57_99 : List CertTree :=
[(B 0x373431 87 (P 0x403f) (B 0x524933 81 (P 0x5755514e4b4639) (B 0x517f765a554639 84 (P 0x4f) (P 0x43)))),(P 0x4c493f3d3c),(P 0x52514943423d3c37),(P 0x524c4b4943),(B 0x3c39 87 (B 0x5d4b4948 66 (P 0x5140) (P 0x51403d)) (B 0x5d49 66 D (P 0x58403d)))]

theorem checkHp1_m52_57_99 : checkKAll (-52) (104) 57 99 (Nat.land 0x200049009200040240000000000000 (rangeMask 57 99)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_57_99 = true := by rfl

def hp1Cert_m52_57_102 : List CertTree :=
[(B 0x342e28221f 84 (B 0x52 81 (P 0x5554514b48423f3d36332a) (P 0x483f378e8d7c5e5d584c978475573d39)) (P 0x736f5b5a55548d8887817f5d524c433a3027)),(K 0x4e4b4948464342403f3d3c3a3734),(P 0x574b48423f8e88705d5a5852514c3c3a393734312e28),(B 0x5d4b3734312e28 84 (P 0x52514e48433f3c3a393027) (B 0x5e58513f3a30 81 (P 0x49403d3c332a) (X 0x82554642403d36 LeafCert.inExtraK0))),(B 0x88423c39343330 87 (P 0x5b5a5857544e4b48) (P 0x5b585476737067645d)),(B 0x34312e2b2822 66 (B 0x5a3d3a 87 (P 0x524e4b48423f3c) (P 0x5d5b527e7b78755755)) (B 0x3d3a 87 (P 0x706d6c5e5d5b5a58554b49464340) (B 0x6c5a57552d 96 (P 0x3736) (P 0x5d542724))))]

theorem checkHp1_m52_57_102 : checkKAll (-52) (107) 57 102 (Nat.land 0x200049009200040240000000000000 (rangeMask 57 102)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_57_102 = true := by rfl

def hp1Cert_m52_57_117 : List CertTree :=
[(B 0x2e2b2822211f 96 (B 0x3f3633302d2a 87 (P 0x735440) (P 0x73555440)) (B 0x37 87 (P 0x5d3f8e8b885855524b403c) (B 0x585240 102 (B 0x5d5a5554333124 81 D (P 0x4b3a36)) (B 0x3124 81 (P 0x725b554e4b463a2d) (B 0x5b554e3a2d 84 (B 0x7f5a4342 99 (P 0x34) (P 0x3d)) (B 0x574336 99 (P 0x3f393027) D)))))),(P 0x544f4e4c4b463a37),(P 0x5752514f4c423f3d3c3a39373431),(P 0x784c493c),(B 0x34312e2b28 84 (P 0x5b55514c488e878457524946433d) (B 0x7f57514330 81 (B 0x463a 87 (P 0x524f4c49483c) (P 0x4e4c49483c)) (P 0x4e4b4846423a36))),(B 0x312e2b28 84 (B 0x528a878446433d 99 (P 0x483930) (P 0x423930)) (B 0x43 96 (B 0x483c36332a 81 (P 0x3f3a) (P 0x874e4b46)) (B 0x37 87 (P 0x6f6a5d5a585552514b3c33) (P 0x6f6d5d5a5554523c33))))]

theorem checkHp1_m52_57_117 : checkKAll (-52) (122) 57 117 (Nat.land 0x200049009200040240000000000000 (rangeMask 57 117)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_57_117 = true := by rfl

def hp0Cert_m52_57 : List (List CertTree) := [hp1Cert_m52_57_84,hp1Cert_m52_57_87,hp1Cert_m52_57_96,hp1Cert_m52_57_99,hp1Cert_m52_57_102,hp1Cert_m52_57_117]

theorem checkHp0_m52_57 : checkHp0Cert (-52) 0x200049009200040240000000000000 57 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [66,81,84,87,96,99,102,117] hp0Cert_m52_57 = true := by
  unfold hp0Cert_m52_57
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_57_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_57_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_57_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_57_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_57_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_57_117 ?_
  rfl

def hp1Cert_m52_66_84 : List CertTree :=
[(P 0x5857554948464342403f2d2b)]

theorem checkHp1_m52_66_84 : checkKAll (-52) (98) 66 84 (Nat.land 0x200049009200040240000000000000 (rangeMask 66 84)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_66_84 = true := by rfl

def hp1Cert_m52_66_87 : List CertTree :=
[(B 0x524e4342403f3c 81 (P 0x5b5a57553d) (P 0x5857554f4c4946))]

theorem checkHp1_m52_66_87 : checkKAll (-52) (101) 66 87 (Nat.land 0x200049009200040240000000000000 (rangeMask 66 87)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 87)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_66_87 = true := by rfl

def hp1Cert_m52_66_96 : List CertTree :=
[(B 0x5852514b464342403d3c3a373331302e2b 81 (P 0x4e) (P 0x76726a5e4e3f)),(B 0x4b 84 (P 0x4342) D)]

theorem checkHp1_m52_66_96 : checkKAll (-52) (110) 66 96 (Nat.land 0x200049009200040240000000000000 (rangeMask 66 96)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 96)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 96)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_66_96 = true := by rfl

def hp1Cert_m52_66_99 : List CertTree :=
[(P 0x5d5b54514f4e4b49484642403f3a3937),(X 0x7257514f4e49484642403f3a3937 (LeafCert.neither [54,26] [(21,[(-30,-1)])] [54,26] [[(21,1),(39,1),(54,1),(59,1),(77,1),(92,1)],[(21,-1),(26,1),(39,-1),(44,1),(72,1),(77,-1),(87,1),(92,-1)]] 0x100020000840008000200000 1 [(-30,-4)])),(P 0x6957765d54514e4b42403f3c3734),(B 0x46403d3a393734 87 (B 0x54514e4948 84 (B 0 81 (P 0x4c) (X 0 LeafCert.inExtraK0)) (P 0x52)) (P 0x5b514e886a574b493c))]

theorem checkHp1_m52_66_99 : checkKAll (-52) (113) 66 99 (Nat.land 0x200049009200040240000000000000 (rangeMask 66 99)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_66_99 = true := by rfl

def hp1Cert_m52_66_102 : List CertTree :=
[(B 0x4e7f786a5d5a575548403d37363331 84 (P 0x58514f3a) (K 0x4f493a)),(P 0x6d6c6a5d5a5542403f3d3c37363331),(B 0x3d3c3a372a28 84 (P 0x635e58544e7f5a52514842) (B 0x78726f645e58525142 87 D (B 0x5d 81 D (K 0)))),(B 0x343331302d 96 (P 0x585754514e46403f3c3a3937362e) (B 0x57885a39 87 (P 0x52514e4642403f) (B 0x514e7f58544240 81 (B 0x4937 84 (P 0x4f) (X 0 LeafCert.inExtraK0)) (B 0x5d49 84 (K 0x3d3a) (K 0x3d3a)))))]

theorem checkHp1_m52_66_102 : checkKAll (-52) (116) 66 102 (Nat.land 0x200049009200040240000000000000 (rangeMask 66 102)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_66_102 = true := by rfl

def hp1Cert_m52_66_117 : List CertTree :=
[(B 0x735a363331302d 96 (B 0x463f 87 (P 0x5854524037) (P 0x402e)) (B 0x46 87 (P 0x403f2e) (B 0x705d5437 84 (B 0x7f75584f 99 (P 0x3d) (X 0 LeafCert.inExtraK0)) (B 0x3f814f 99 (P 0x422b) D)))),(B 0x883931 81 (B 0x8e574b4642 96 (P 0x40814e3f) (B 0 87 (P 0x403f332e) (P 0x5b514f817572705d5854))) (B 0x8e735742 96 (P 0x40814e3f33) (B 0 87 (P 0x403f3c3a37332e) (X 0x81726d5b4f4e493733 (LeafCert.neither [72,26] [(21,[(-63,1)])] [72,26] [[(21,1),(39,1),(59,1),(72,1),(77,1),(110,1)],[(21,-1),(26,1),(39,-1),(44,1),(54,1),(59,-1),(105,1),(110,-1)]] 0x4000000021000800008000200000 1 [(-63,3)]))))),(B 0x55544b3c3736 84 (P 0x755852) (P 0x5d5852)),(P 0x755855544b3c3736),(B 0x7357483931 81 (B 0x8e4642 87 (P 0x40814e3f) (B 0 96 (P 0x403f332e) (P 0x5b514f817572705d5854))) (B 0x8e42 87 (P 0x40814e3f) (B 0 96 (P 0x403f332e) (X 0x81726d5b4f4e4937 (LeafCert.neither [54,26] [(21,[(-63,-1)])] [54,26] [[(21,1),(54,1),(59,1),(72,1),(92,1),(110,1)],[(21,-1),(26,1),(72,-1),(77,1),(87,1),(92,-1),(105,1),(110,-1)]] 0x4000100001000840000000200000 1 [(-63,-3)]))))),(B 0x5a363331302d 96 (B 0x463f 87 (P 0x726f5e51705d524037) (P 0x402e)) (B 0x46 87 (P 0x403f2e) (B 0x7f705d544037 99 (B 0x4f49 84 (K 0x3d3a2b) (X 0x3a (LeafCert.inExtraNotLoss 0x4000900001000a40000000200000 1 [(-78,2)]))) (B 0x5b4f49 84 (K 0x3a2b) (K 0x3a2b)))))]

theorem checkHp1_m52_66_117 : checkKAll (-52) (131) 66 117 (Nat.land 0x200049009200040240000000000000 (rangeMask 66 117)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 117)) (-52))))) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) hp1Cert_m52_66_117 = true := by rfl

def hp0Cert_m52_66 : List (List CertTree) := [hp1Cert_m52_66_84,hp1Cert_m52_66_87,hp1Cert_m52_66_96,hp1Cert_m52_66_99,hp1Cert_m52_66_102,hp1Cert_m52_66_117]

theorem checkHp0_m52_66 : checkHp0Cert (-52) 0x200049009200040240000000000000 66 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [81,84,87,96,99,102,117] hp0Cert_m52_66 = true := by
  unfold hp0Cert_m52_66
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_66_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_66_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_66_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_66_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_66_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m52_66_117 ?_
  rfl

def hp0Cert_m52_81 : List (List CertTree) :=
[[],[],[(B 0x5e5d5a57544e4b48433f3c 87 (X 0x52494640 LeafCert.inExtraK0) (P 0x3d))],[(B 0x5d5754514e8885764b4946403d3a37342e2b28 87 (P 0x58524f) (P 0x58524f)),(B 0x4e4946403d3a3734312d2b28 84 (P 0x5d5b585754512a) (P 0x5d5b57545251393630)),(B 0x57514e494846403f3d3a393736342e2b2a28 87 (P 0x5d58555452) (P 0x5b58545227))],[(B 0x3f8e88574b4342392d2b28 87 (B 0x5d5a54514e3d31 96 (P 0x5b4f4c2e) (P 0x5b5855524f463a37)) (B 0x513d31 96 (X 0x6f5e5d5a585554524e4037 LeafCert.inExtraK0) (P 0x5b585554524f4e462e))),(B 0x7c5a4e4b403c3a37 84 (P 0x5b5857555243) (K 0x75726a5e5d58524f)),(B 0x765a4e4b46403c3a37 84 (P 0x5e5d5b58575243) (K 0x6f6a5e5d5b5852)),(B 0x5d5a544e8e7f42398857514b48342d2b28 87 (B 0x31 96 (P 0x5b4f4c) (P 0x55524f4c)) (B 0x3d 96 (P 0x524f4c2e) (P 0x58524f4c46403a37)))],[(B 0x57514e4b43423f 87 (B 0x815440 96 (B 0x52 99 (B 0 102 (P 0x46) (X 0 LeafCert.inExtraK0)) (P 0x4f)) (P 0x5552)) (B 0x543d 96 (B 0x5852 102 (B 0 99 (K 0) (P 0x4c)) (P 0x46)) (B 0x58 102 (B 0x49 99 (P 0x4f) (X 0 LeafCert.inExtraK0)) (P 0x5b49)))),(B 0x5a514e4b403f2e2d2b 99 (B 0x6a58 102 (B 0x55 96 (P 0x4f) (P 0x49)) (B 0x55 96 (P 0x49) (K 0))) (B 0x6a58 96 (B 0x52 102 (P 0x46) D) (P 0x5552))),(B 0x706f6a5d5a554b403f 99 (P 0x5849) D),(B 0x706f6a5d5a554b403f 99 (P 0x5849) (K 0x49))]]

theorem checkHp0_m52_81 : checkHp0Cert (-52) 0x200049009200040240000000000000 81 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [84,87,96,99,102,117] hp0Cert_m52_81 = true := by rfl

def hp0Cert_m52_84 : List (List CertTree) :=
[[],[(P 0x6c5e5d5a58575554514c2d2b2a)],[(P 0x5d5b5a5857555452513c3a393634312e2b),(P 0x5b5a58575554525137363433302a)],[(B 0x5e5d5a5754514e4843423f 96 (X 0x58524c46 LeafCert.inExtraK0) (P 0x40)),(B 0x4e4643423a 87 (P 0x5b5a58575451) (X 0x765e5a58575552514f4c49403d LeafCert.inExtraK0)),(B 0x5e5d5a5754514e4843423f 96 (P 0x40) (K 0x584f4c46))],[(B 0x814b43403a393736313028 96 (P 0x52514e48463f) (B 0x5451705d524846 99 (B 0x4f 102 (P 0x49) (X 0 LeafCert.inExtraK0)) (P 0x584f))),(P 0x786f635e5d58575452514e4b4843423f363330),(X 0x7254514f4e4b49484643423f (LeafCert.neither [72,44] [(39,[(-30,1)])] [72,44] [[(39,1),(54,1),(72,1),(77,1),(92,1),(110,1)],[(39,-1),(44,1),(54,-1),(59,1),(87,1),(92,-1),(105,1),(110,-1)]] 0x4000100021000040008000000000 1 [(-30,3)])),(K 0x635e5d54514f4e4b49484643423f)]]

theorem checkHp0_m52_84 : checkHp0Cert (-52) 0x200049009200040240000000000000 84 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [87,96,99,102,117] hp0Cert_m52_84 = true := by rfl

def hp0Cert_m52_87 : List (List CertTree) :=
[[(P 0x6c695e5d5b5a585754514c4b49484639)],[(X 0x498d6f5e5d5b5854524e4b42403d3a39373330 (LeafCert.neither [21,57] [(51,[(-51,1)]),(66,[(-45,-1)])] [66,51] [[(57,1),(65,1),(66,1),(72,1),(74,1),(80,1)],[(21,-1),(30,-1),(51,2),(54,-1),(57,-1),(65,-1),(71,1),(72,-1),(74,-1),(77,-1),(86,1),(92,-1),(95,1),(110,-1),(116,-1)]] 0x105060200000000000000 1 [(-51,1)])),(B 0x5d5a57544e4b 96 (X 0x665e554c LeafCert.inExtraK0) (K 0x5e58524f))],[(B 0x514e4b 99 (P 0x49) (P 0x524f))]]

theorem checkHp0_m52_87 : checkHp0Cert (-52) 0x200049009200040240000000000000 87 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [96,99,102,117] hp0Cert_m52_87 = true := by rfl

def hp0Cert_m52_96 : List (List CertTree) :=
[[],[],[(B 0x5a5752514e4b3f3c 102 (P 0x55544f4c403d) (P 0x5b58544f463d)),(K 0x5d5b5a52514f4e4b49403f)]]

theorem checkHp0_m52_96 : checkHp0Cert (-52) 0x200049009200040240000000000000 96 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [99,102,117] hp0Cert_m52_96 = true := by rfl

def hp0Cert_m52_99 : List (List CertTree) :=
[[],[(K 0x58555452514f4e4c4b49484642403f)]]

theorem checkHp0_m52_99 : checkHp0Cert (-52) 0x200049009200040240000000000000 99 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [102,117] hp0Cert_m52_99 = true := by rfl

def hp0Cert_m52_102 : List (List CertTree) :=
[[]]

theorem checkHp0_m52_102 : checkHp0Cert (-52) 0x200049009200040240000000000000 102 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [117] hp0Cert_m52_102 = true := by rfl

def hp0Cert_m52_117 : List (List CertTree) :=
[]

theorem checkHp0_m52_117 : checkHp0Cert (-52) 0x200049009200040240000000000000 117 (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) [] hp0Cert_m52_117 = true := by rfl

def treeCert_m52 : List (List (List CertTree)) := [hp0Cert_m52_54,hp0Cert_m52_57,hp0Cert_m52_66,hp0Cert_m52_81,hp0Cert_m52_84,hp0Cert_m52_87,hp0Cert_m52_96,hp0Cert_m52_99,hp0Cert_m52_102,hp0Cert_m52_117]

theorem checkTree_m52 : checkForSCert (-52) (inExtraK0 (-52)) (inExtra (-52)) (inLoss (-52)) treeCert_m52 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-52 : Int))) = 0x200049009200040240000000000000 := by rfl
  have hA : (Nat.land 0x200049009200040240000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x200049009200040240000000000000 = [54,57,66,81,84,87,96,99,102,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m52
  refine checkForSCertLoop_cons checkHp0_m52_54 ?_
  refine checkForSCertLoop_cons checkHp0_m52_57 ?_
  refine checkForSCertLoop_cons checkHp0_m52_66 ?_
  refine checkForSCertLoop_cons checkHp0_m52_81 ?_
  refine checkForSCertLoop_cons checkHp0_m52_84 ?_
  refine checkForSCertLoop_cons checkHp0_m52_87 ?_
  refine checkForSCertLoop_cons checkHp0_m52_96 ?_
  refine checkForSCertLoop_cons checkHp0_m52_99 ?_
  refine checkForSCertLoop_cons checkHp0_m52_102 ?_
  refine checkForSCertLoop_cons checkHp0_m52_117 ?_
  rfl

def hp1Cert_m51_65_102 : List CertTree :=
[(P 0x4e4441403f3e3d3a38),(B 0x514a423f 72 (P 0x4f4e49) (B 0x49 80 (P 0x5b735d5845) (P 0x5b5a4c45))),(B 0x403f37363130 72 (P 0x74736f655f5d5b5854514e44) (B 0x73715d5b5049474234 81 D (B 0 86 D (K 0)))),(P 0x5a504f4a4942),(B 0x5a4f4a4942 72 (P 0x47) (X 0x5c4c (LeafCert.inLossNotExtra [29] [(50,[(-52,1)])] [50] [[(29,1),(50,2),(66,1),(71,1),(87,1)]]))),(B 0x53413d3a38 80 (P 0x5c54504e4c403f) (B 0x7d544e3f 81 (P 0x47) (B 0x5c50 77 (P 0x3c) (B 0 86 (X 0x40 (LeafCert.inLossNotExtra [29] [(50,[(-52,1)])] [50] [[(29,1),(50,2),(59,1),(66,1),(71,1),(80,1),(87,1)]])) (K 0x4540)))))]

theorem checkHp1_m51_65_102 : checkKAll (-51) (116) 65 102 (Nat.land 0x304240804321020000000000000000 (rangeMask 65 102)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 102)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_65_102 = true := by rfl

def hp1Cert_m51_65_105 : List CertTree :=
[(B 0x3618 81 (P 0x4f474542403f3d3c) (B 0x40 86 (B 0x4a45423f3d3c 77 (P 0x514b) (P 0x5a4b)) (B 0x52 77 (P 0x5e5a4f4b433c) (P 0x5c4c807a5e5a4b423c))))]

theorem checkHp1_m51_65_105 : checkKAll (-51) (119) 65 105 (Nat.land 0x304240804321020000000000000000 (rangeMask 65 105)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 105)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_65_105 = true := by rfl

def hp1Cert_m51_65_110 : List CertTree :=
[(B 0x517a4e443e3d36 102 (P 0x33) D),(B 0x5d534442413a36333231 80 D (B 0x3f 95 D (B 0x37 81 (P 0x38) (B 0x4d 77 (P 0x34) (B 0 86 (X 0x40 (LeafCert.inLossNotExtra [29] [(50,[(-60,1)])] [50] [[(29,1),(50,2),(66,1),(71,1),(74,1),(87,1),(95,1)]])) (K 0x403d)))))),(B 0x3d3631 102 (B 0x45424033 72 D (P 0x5344)) D)]

theorem checkHp1_m51_65_110 : checkKAll (-51) (124) 65 110 (Nat.land 0x304240804321020000000000000000 (rangeMask 65 110)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 110)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 110)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_65_110 = true := by rfl

def hp1Cert_m51_65_117 : List CertTree :=
[(B 0x824744413e3a 95 (P 0x4e3f) (P 0x5d7153)),(B 0x5143 86 (P 0x4a42403f3c) (B 0x403f3c 81 (P 0x574b3b) (P 0x5f5e5a4f4e4b37))),(B 0x80786f514a403b 77 (P 0x43) (P 0x4b)),(B 0x88595652514f4a4036 77 D (B 0x715e3f 72 (P 0x3a) (P 0x3d))),(B 0x4d403f 72 (P 0x4441) (P 0x5b5554535041)),(B 0x5131302d2b 81 (P 0x88807871504d4a403a29) (B 0x40854d 72 (P 0x63625f443f37) (B 0x5f37 77 (P 0x5842) (B 0 86 (P 0x4b45) (B 0 95 (X 0x55544e4c453f LeafCert.inExtraK0) (K 0x5d5b554e453d)))))),(B 0x5143 86 (P 0x4a42403f3c) (B 0x403c 81 (P 0x574f4d4b473b) (P 0x5f5e5a4f4b37))),(B 0x825344413e3a 95 (P 0x4e40) (P 0x5b524e))]

theorem checkHp1_m51_65_117 : checkKAll (-51) (131) 65 117 (Nat.land 0x304240804321020000000000000000 (rangeMask 65 117)) (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 65) (Nat.shiftLeft 1 117)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_65_117 = true := by rfl

def hp0Cert_m51_65 : List (List CertTree) := [hp1Cert_m51_65_102,hp1Cert_m51_65_105,hp1Cert_m51_65_110,hp1Cert_m51_65_117]

theorem checkHp0_m51_65 : checkHp0Cert (-51) 0x304240804321020000000000000000 65 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [72,77,80,81,86,95,102,105,110,116,117] hp0Cert_m51_65 = true := by
  unfold hp0Cert_m51_65
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_65_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_65_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_65_110 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_65_117 ?_
  rfl

def hp0Cert_m51_72 : List (List CertTree) :=
[[(P 0x55)],[],[(B 0x514744433e3d3c38 80 (P 0x675f) (P 0x6c5a7d5f58)),(B 0x88725756504b4a474441403e3b38322f 77 D (P 0x42)),(P 0x564f),(B 0x4e47443e3834322e2b29 80 (P 0x735f5c54504d) D),(B 0x5f47443e3d 77 (P 0x51) (P 0x5d54423f)),(B 0x514744433e3d3c38 81 (P 0x3b) (P 0x6c5e5d5a4d))],[(B 0x51342f2a 81 D (P 0x7d78584a3b322c)),(P 0x53494744),(B 0x78504a484441403e3b383432312f 86 (B 0x5a 95 (B 0 105 (P 0x42) (B 0 102 (K 0) D)) (P 0x53)) (P 0x5e5a)),(P 0x3c3b3a),(P 0x3f3e3d3b37343332),(B 0x59574947444342403e3d3734322f 102 (P 0x4c3f) D),(B 0x44 102 (B 0x56413e 80 D (P 0x4f)) D)],[(P 0x6c5d474441),(P 0x564b47),(B 0x4441 95 (P 0x534e) (P 0x5d524e)),(B 0x513a 102 (P 0x564e3f) D)]]

theorem checkHp0_m51_72 : checkHp0Cert (-51) 0x304240804321020000000000000000 72 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [77,80,81,86,95,102,105,110,116,117] hp0Cert_m51_72 = true := by rfl

def hp1Cert_m51_77_102 : List CertTree :=
[(B 0x5f5147423f3e342b2a24 81 (P 0x3b3722) (B 0x885a56504d3633 86 (B 0x4f4e4b 95 (X 0x5249 LeafCert.inExtraK0) (X 0x5249 LeafCert.inExtraK0)) (B 0x5d58524f4e4b3c 95 (P 0x3a) (K 0x45)))),(P 0x3b),(X 0x5c5a595554514e4b494543423f38373433 LeafCert.inExtraK0),(B 0x5d5351504e4c413e3d3a37363331302f2a28 86 (X 0x52 LeafCert.inExtraK0) (P 0x4b))]

theorem checkHp1_m51_77_102 : checkKAll (-51) (128) 77 102 (Nat.land 0x304240804321020000000000000000 (rangeMask 77 102)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 102)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_77_102 = true := by rfl

def hp1Cert_m51_77_105 : List CertTree :=
[(B 0x7f695957514d47433b 80 (P 0x3a) D),(P 0x585349428070575652514a43403c343330),(P 0x595753514d4b4443423f3d3c302f2e2d),(B 0x5851433e3c363433302d24 95 (P 0x534e) (P 0x7d5e5d4e4c49))]

theorem checkHp1_m51_77_105 : checkKAll (-51) (131) 77 105 (Nat.land 0x304240804321020000000000000000 (rangeMask 77 105)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 105)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_77_105 = true := by rfl

def hp1Cert_m51_77_110 : List CertTree :=
[(B 0x5f443e3d22 95 D (P 0x675d5c4e4d4c49)),(B 0x4d4b444339322c2a 95 (P 0x4f) (P 0x5a51504c)),(P 0x745a595753514d4443423e3d)]

theorem checkHp1_m51_77_110 : checkKAll (-51) (136) 77 110 (Nat.land 0x304240804321020000000000000000 (rangeMask 77 110)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 110)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 110)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_77_110 = true := by rfl

def hp1Cert_m51_77_116 : List CertTree :=
[(B 0x5f47342a 102 (B 0x563e36 105 (P 0x3f3c30) (B 0x4e938e423f33 95 (P 0x534f4d49453a) (B 0x40855b4945 81 (P 0x29) (B 0 86 D (B 0 110 D (X 0 (LeafCert.inLossNotExtra [32] [(71,[(-42,-1)])] [71] [[(32,1),(35,1),(57,1),(71,2),(74,1),(96,1),(110,1)]]))))))) D),(B 0x5c81725f51473b3834 102 (P 0x453c36) D),(P 0x58564f4d4743),(B 0x504f4d4b474342403e3d3c3b3634 95 (P 0x3a37) (X 0x37 (LeafCert.inLossNotExtra [32] [(71,[(-31,1)])] [71] [[(32,1),(57,1),(71,2),(96,1),(110,1)]]))),(P 0x534f4b47444342403f3e3c383734),(P 0x584d47433e)]

theorem checkHp1_m51_77_116 : checkKAll (-51) (142) 77 116 (Nat.land 0x304240804321020000000000000000 (rangeMask 77 116)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 116)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 116)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_77_116 = true := by rfl

def hp1Cert_m51_77_117 : List CertTree :=
[(B 0 110 (P 0x8582745f5c443e) (B 0x5f3d3a 81 (P 0x3b37) (B 0x4037 105 (P 0x57514f) (B 0x584f3f 86 (B 0x4b 102 (B 0x42 95 (X 0x5249 LeafCert.inExtraK0) (X 0x4945 LeafCert.inExtraK0)) D) (P 0x3c))))),(P 0x5f47403d3b),(B 0x43403d 105 (P 0x4f3f) (B 0x3f 102 (B 0x735a42 95 (X 0x4945 LeafCert.inExtraK0) (X 0x4945 LeafCert.inExtraK0)) D)),(P 0x55524e4c4b43),(P 0x705f5e5a5958575143),(P 0x413e3d),(B 0 102 (B 0x56433e 81 (P 0x38) (B 0x5f4d3b 105 (P 0x50) (B 0x5a42 86 D (P 0x4b3f3c)))) D)]

theorem checkHp1_m51_77_117 : checkKAll (-51) (143) 77 117 (Nat.land 0x304240804321020000000000000000 (rangeMask 77 117)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 117)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 117)) (-51))))) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) hp1Cert_m51_77_117 = true := by rfl

def hp0Cert_m51_77 : List (List CertTree) := [hp1Cert_m51_77_102,hp1Cert_m51_77_105,hp1Cert_m51_77_110,hp1Cert_m51_77_116,hp1Cert_m51_77_117]

theorem checkHp0_m51_77 : checkHp0Cert (-51) 0x304240804321020000000000000000 77 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [80,81,86,95,102,105,110,116,117] hp0Cert_m51_77 = true := by
  unfold hp0Cert_m51_77
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_77_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_77_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_77_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_77_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m51_77_117 ?_
  rfl

def hp0Cert_m51_80 : List (List CertTree) :=
[[(P 0x5550413823),(B 0x705a59524b493d3736 95 (P 0x5d) (K 0x5e554e4c)),(K 0x5d5c5b53504f4e302f2d2b)],[(P 0x4123),(B 0x5d675f57514d423f3c 86 (P 0x6d5a4b) (P 0x55524b45))],[(P 0x564f4e),(B 0x53524f4b494441403e 102 (B 0x544d3f 95 D (K 0)) D),(B 0x54534f4d4c494544424140 95 D (K 0)),(B 0x5c595753514d4c44 102 (P 0x42) D)],[(B 0x4f4e4a4741403f3b3a 86 (P 0x56) (P 0x5c)),(B 0x5c565147403e3d3b3736312c2b28 95 D (P 0x433f3a34)),(B 0x5a564e4d4947403f3e3b3a3531 95 (P 0x534f37) (B 0x4c37 86 D (X 0 (LeafCert.neither [35,50] [] [35,50] [[(35,1),(57,1),(71,1),(74,1),(96,1),(110,1)],[(50,1),(59,1),(72,1),(81,1),(86,1),(95,1)]] 0x4001804205800a04000800000000 1 [])))),(B 0x5c56524b47403e3d3b3736312c2b28 95 D (P 0x4f4e4c493f3a34))],[(P 0x635e4e4b4a41403f3b3a38),(B 0x593f3d3c3633302d2b 81 (P 0x56524e4b4a45) (B 0x85564f4a 105 (P 0x735852514b493b) (P 0x5e524b492e))),(B 0x5d5b555451504b493f3d 81 D (K 0)),(P 0x57514443423f3d),(P 0x4e4441403f),(B 0x49403f3e3b3a38 102 (B 0x564d 95 (P 0x4f4e4c) (B 0x4c 86 (P 0x3c) (B 0x4e45 105 (P 0x42) (B 0 110 D (K 0))))) D)]]

theorem checkHp0_m51_80 : checkHp0Cert (-51) 0x304240804321020000000000000000 80 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [81,86,95,102,105,110,116,117] hp0Cert_m51_80 = true := by rfl

def hp0Cert_m51_81 : List (List CertTree) :=
[[],[],[(P 0x4241403e3d3c3b3a3833322c2b),(P 0x302c2b),(P 0x2a)],[(B 0x5e817f6f59564a473b3834 102 (P 0x3f) D),(P 0x444342403e3b38),(P 0x706c5e4c4a474441403f3e3b383432312e2c)],[(P 0x4e4d4b4a47),(P 0x5a4e4b4a4741403f3b3a)]]

theorem checkHp0_m51_81 : checkHp0Cert (-51) 0x304240804321020000000000000000 81 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [86,95,102,105,110,116,117] hp0Cert_m51_81 = true := by rfl

def hp0Cert_m51_86 : List (List CertTree) :=
[[(K 0x5c5b555453524f4e41403c)],[(P 0x6d5f5a5857514f4b42403e3d3c35302d2a)],[(B 0x5a5453524f4d4b 95 D (K 0x4c))],[(P 0x553a373431),(P 0x3534),(P 0x534f4d4c44403e3d),(P 0x4947403e3d3b38)],[(P 0x524f49403d),(P 0x4d),(B 0x53524f41403d 95 (B 0x4e 102 (P 0x54) D) (P 0x5b4e)),(P 0x564f4e4d)]]

theorem checkHp0_m51_86 : checkHp0Cert (-51) 0x304240804321020000000000000000 86 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [95,102,105,110,116,117] hp0Cert_m51_86 = true := by rfl

def hp0Cert_m51_95 : List (List CertTree) :=
[[],[(P 0x3e363533)],[(P 0x42)],[(P 0x5352504e4d4c474540)],[(B 0x625f5c5b564e 105 (P 0x4f) (K 0)),(P 0x5951),(B 0x5451 105 (P 0x58) (P 0x5a))]]

theorem checkHp0_m51_95 : checkHp0Cert (-51) 0x304240804321020000000000000000 95 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [102,105,110,116,117] hp0Cert_m51_95 = true := by rfl

def hp0Cert_m51_102 : List (List CertTree) :=
[[],[(P 0x5a57565553523c)],[(P 0x706d5f5e5c5a595756504d4c47),(P 0x5453)],[(B 0x5a56514e 110 (P 0x5b5554) (B 0x5f5554 105 (P 0x4f) (K 0)))]]

theorem checkHp0_m51_102 : checkHp0Cert (-51) 0x304240804321020000000000000000 102 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [105,110,116,117] hp0Cert_m51_102 = true := by rfl

def hp0Cert_m51_105 : List (List CertTree) :=
[]

theorem checkHp0_m51_105 : checkHp0Cert (-51) 0x304240804321020000000000000000 105 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [110,116,117] hp0Cert_m51_105 = true := by rfl

def hp0Cert_m51_110 : List (List CertTree) :=
[]

theorem checkHp0_m51_110 : checkHp0Cert (-51) 0x304240804321020000000000000000 110 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [116,117] hp0Cert_m51_110 = true := by rfl

def hp0Cert_m51_116 : List (List CertTree) :=
[]

theorem checkHp0_m51_116 : checkHp0Cert (-51) 0x304240804321020000000000000000 116 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [117] hp0Cert_m51_116 = true := by rfl

def hp0Cert_m51_117 : List (List CertTree) :=
[]

theorem checkHp0_m51_117 : checkHp0Cert (-51) 0x304240804321020000000000000000 117 (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) [] hp0Cert_m51_117 = true := by rfl

def treeCert_m51 : List (List (List CertTree)) := [hp0Cert_m51_65,hp0Cert_m51_72,hp0Cert_m51_77,hp0Cert_m51_80,hp0Cert_m51_81,hp0Cert_m51_86,hp0Cert_m51_95,hp0Cert_m51_102,hp0Cert_m51_105,hp0Cert_m51_110,hp0Cert_m51_116,hp0Cert_m51_117]

theorem checkTree_m51 : checkForSCert (-51) (inExtraK0 (-51)) (inExtra (-51)) (inLoss (-51)) treeCert_m51 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-51 : Int))) = 0x304240804321020000000000000000 := by rfl
  have hA : (Nat.land 0x304240804321020000000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x304240804321020000000000000000 = [65,72,77,80,81,86,95,102,105,110,116,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m51
  refine checkForSCertLoop_cons checkHp0_m51_65 ?_
  refine checkForSCertLoop_cons checkHp0_m51_72 ?_
  refine checkForSCertLoop_cons checkHp0_m51_77 ?_
  refine checkForSCertLoop_cons checkHp0_m51_80 ?_
  refine checkForSCertLoop_cons checkHp0_m51_81 ?_
  refine checkForSCertLoop_cons checkHp0_m51_86 ?_
  refine checkForSCertLoop_cons checkHp0_m51_95 ?_
  refine checkForSCertLoop_cons checkHp0_m51_102 ?_
  refine checkForSCertLoop_cons checkHp0_m51_105 ?_
  refine checkForSCertLoop_cons checkHp0_m51_110 ?_
  refine checkForSCertLoop_cons checkHp0_m51_116 ?_
  refine checkForSCertLoop_cons checkHp0_m51_117 ?_
  rfl

def hp1Cert_m49_51_60 : List CertTree :=
[]

theorem checkHp1_m49_51_60 : checkKAll (-49) (62) 51 60 (Nat.land 0x1000009001200041048000000000000 (rangeMask 51 60)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (-49))))) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) hp1Cert_m49_51_60 = true := by rfl

def hp1Cert_m49_51_66 : List CertTree :=
[(B 0x5e5754514e4c49 60 (P 0x5b5a55) D)]

theorem checkHp1_m49_51_66 : checkKAll (-49) (68) 51 66 (Nat.land 0x1000009001200041048000000000000 (rangeMask 51 66)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 66)) (-49))))) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) hp1Cert_m49_51_66 = true := by rfl

def hp1Cert_m49_51_81 : List CertTree :=
[(P 0x706d605e5d58524f4c4946403d3a39),(P 0x5d58574f4e4c4b494645)]

theorem checkHp1_m49_51_81 : checkKAll (-49) (83) 51 81 (Nat.land 0x1000009001200041048000000000000 (rangeMask 51 81)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 81)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 81)) (-49))))) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) hp1Cert_m49_51_81 = true := by rfl

def hp1Cert_m49_51_84 : List CertTree :=
[(P 0x6a605e5b524f4c4943403f3d3a39),(B 0x4e4b43403f3a34 66 (P 0x5e555451494539) (P 0x5452887f72665d5a554c49)),(B 0x4943 54 (P 0x605e5b585251) (K 0x755e5b5857514f)),(P 0x67605e5b574f4c4943403f3d3a39)]

theorem checkHp1_m49_51_84 : checkKAll (-49) (86) 51 84 (Nat.land 0x1000009001200041048000000000000 (rangeMask 51 84)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (-49))))) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) hp1Cert_m49_51_84 = true := by rfl

def hp1Cert_m49_51_96 : List CertTree :=
[(B 0x34312e2b2a 84 (P 0x5e5d5a57544b4542853f39363330) (B 0 60 (B 0x5b3a393633 81 (P 0x5e5a5754524b463c) (B 0x60524b45 66 (P 0x554f3c) (P 0x4c434240))) D)),(B 0x4e403c3734 84 (P 0x755d524b45423f3a36) (B 0x49453a36 81 (P 0x57524639) (B 0x605d5b524b 66 D (X 0 (LeafCert.neither [17,32] [] [17,32] [[(17,1),(35,-1),(44,1),(54,1),(72,-1),(81,1)],[(32,1),(39,1),(50,-1),(57,-1),(59,1),(66,1)]] 0 1 []))))),(B 0x70605b5a524b42403f3a37 66 D (B 0 81 D (K 0)))]

theorem checkHp1_m49_51_96 : checkKAll (-49) (98) 51 96 (Nat.land 0x1000009001200041048000000000000 (rangeMask 51 96)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (-49))))) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) hp1Cert_m49_51_96 = true := by rfl

def hp1Cert_m49_51_99 : List CertTree :=
[(B 0x31302e2b2a 60 (B 0x3c393736332d 81 (P 0x585754514b464542) (B 0x584b 66 (P 0x42403d) (P 0x8464605e5740))) (P 0x6a605e5b58524f4c3d3a8d7e5d3c37)),(B 0x4e302b25 54 (P 0x4945403736) (B 0x40312e27 81 (B 0x88574f4c87845d524b46362d 84 D (B 0x45 66 (P 0x2a) (X 0x33 LeafCert.inExtraK0))) (B 0x4c8d69605d57524f3d362d 66 (P 0x4539) (B 0x5e5a39 84 (X 0x2a LeafCert.inExtraK0) (P 0x422a))))),(B 0x5d553a302b 81 (B 0x755b39 54 (P 0x54514f403d) (P 0x57545145403d36)) (P 0x7f725e575440845b5a584c49)),(P 0x4c4b4946),(B 0x5d554b3a302b 54 (B 0x4f4c43403c39 81 (X 0x5142 LeafCert.inExtraK0) (P 0x36)) (B 0x4039 81 (P 0x4f4c493d36) (P 0x5e5b5754514f3d36))),(B 0x4031302e2b2a 60 (B 0x528d884e3c3736332d 66 (P 0x7e5d5755) (P 0x76695d5a57)) (B 0x523c3734 81 (P 0x5857514542393633) (B 0x58 84 (B 0x8e8b88605a514b 66 D (P 0x3d)) (P 0x887f726a605b5a5136))))]

theorem checkHp1_m49_51_99 : checkKAll (-49) (101) 51 99 (Nat.land 0x1000009001200041048000000000000 (rangeMask 51 99)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (-49))))) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) hp1Cert_m49_51_99 = true := by rfl

def hp1Cert_m49_51_120 : List CertTree :=
[(P 0x5d4f4c4943403d3a312e2d2b28272522211f),(B 0x5d3a312b28251f1c161210 66 (B 0x524f4c494340372e2d2a15 81 D (P 0x42)) (B 0x4e4c494340372e21 99 (B 0xa64f30 81 (P 0x69604b) (B 0x542d24 84 D (P 0x422a))) (B 0x4f1b 84 (P 0x524b3f3c2a) (B 0x94542a 81 (B 0x5139 96 D (X 0 LeafCert.inExtraK0)) (P 0x575239))))),(B 0x4c8a814e3a312e2d2b 81 (P 0x4b4942) (P 0x6f584942)),(P 0x4f4c4b494342403d3a3731302e2d2b2825),(P 0x3f36),(P 0x8b817e524f4c493f3c3a37312e2b2825211f),(B 0x4f4c4943403a3734312e2b2825211f1c 81 (P 0x57544b302d) (P 0x605e5239302d24))]

theorem checkHp1_m49_51_120 : checkKAll (-49) (122) 51 120 (Nat.land 0x1000009001200041048000000000000 (rangeMask 51 120)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (-49))))) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) hp1Cert_m49_51_120 = true := by rfl

def hp0Cert_m49_51 : List (List CertTree) := [hp1Cert_m49_51_60,hp1Cert_m49_51_66,hp1Cert_m49_51_81,hp1Cert_m49_51_84,hp1Cert_m49_51_96,hp1Cert_m49_51_99,hp1Cert_m49_51_120]

theorem checkHp0_m49_51 : checkHp0Cert (-49) 0x1000009001200041048000000000000 51 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [54,60,66,81,84,96,99,120] hp0Cert_m49_51 = true := by
  unfold hp0Cert_m49_51
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m49_51_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m49_51_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m49_51_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m49_51_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m49_51_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m49_51_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m49_51_120 ?_
  rfl

def hp0Cert_m49_54 : List (List CertTree) :=
[[],[],[(B 0x765d5b5546433d 66 (P 0x4f4c45) (P 0x4f4c494542))],[(B 0x5a524f4e4c49433f3d3c3a373634312e 66 (X 0x5d6a584533 LeafCert.inExtraK0) (K 0x58574b4533)),(P 0x54525139373634),(P 0x5451)],[(B 0x3734312e 81 (B 0x847e5d4636 66 (B 0x6f605b4c403c 84 D (P 0x42)) (B 0x75604f 84 (X 0x5245 (LeafCert.neitherK0 [(29,[(-55,-1),(-40,-1)])])) (X 0x514542 LeafCert.inExtraK0))) (B 0x3d36 66 (B 0x5b4f49403c39 84 (P 0x4c3f3a33) (X 0x5e5d58575133 LeafCert.inExtraK0)) (B 0x85605d494039 84 (X 0x5e57555451 LeafCert.inExtraK0) (P 0x4c43423a33)))),(B 0x7e5246403d3c37 66 (P 0x5854514b45) D),(P 0x54514b453f3d3c3a393734)],[(B 0x765d55524e433d3c3a373431302e 66 D (P 0x42)),(P 0x524f4b4943),(P 0x4b49464543423d3c),(B 0x524c49433d3c37 81 (P 0x39) (X 0x7c544f42 LeafCert.inExtraK0)),(B 0x39 60 (P 0x5b58524f4943403d3a) (P 0x584f49817e6f5d3d3c))],[(B 0x438d87845d31302e2d282725 66 (P 0x4039362a) (B 0 96 (B 0x4536 81 D (B 0x54 84 (P 0x4b) (P 0x51))) (B 0x4c36 81 (P 0x5a5745) (P 0x5a584945)))),(P 0x4b423c3a3936),(P 0x45423c),(P 0x5b5a524b46423d),(B 0x55423c36 84 (P 0x433d) (P 0x4b453d))]]

theorem checkHp0_m49_54 : checkHp0Cert (-49) 0x1000009001200041048000000000000 54 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [60,66,81,84,96,99,120] hp0Cert_m49_54 = true := by rfl

def hp0Cert_m49_60 : List (List CertTree) :=
[[],[(P 0x575554524c4b494645)],[(P 0x4f4e4c4b),(P 0x5a555452514e4b4645423f)],[(B 0x5d4e403c393736 81 (P 0x69605a555452514b4542) (B 0x605449423d 84 (P 0x46453f) (P 0x70584c4b453a))),(P 0x58514e4c494645434240302e2d),(B 0x5d55514e4942403f3c3a37342e2d28 81 (P 0x46453d302a) (P 0x765e57524f464543362a))],[(P 0x7857517c765a4e43403d3c3a),(K 0x5b544f4c4b49464543423d3c3a3937363433302e),(B 0x755d554e4b433d3c3a3734 81 (P 0x4536) (P 0x54514f4945)),(B 0x4e3c37 66 (B 0x5a403a 84 (B 0x514b4342 81 (P 0x46) (P 0x575452)) (P 0x847875725d554342)) (P 0x585754517f7c5d52403d3a39))],[(B 0x918e885d3c372e2d2a282524 99 (P 0x57554b42) (B 0 84 (B 0x4f8d8784817e5746 96 (P 0x51) (P 0x45)) (B 0x54517f58493a8d57 81 (P 0x3d) (B 0 96 (X 0 LeafCert.inExtraK0) (P 0x40))))),(P 0x55524f4c49433d3c3a39373634302e2d2b2825),(P 0x46403f3c3734),(B 0x4b87528e7f5445403f3c3734 81 D (K 0x5a4f4c)),(P 0x55524f4c49433d3c3a39373634302e2d2b2825)]]

theorem checkHp0_m49_60 : checkHp0Cert (-49) 0x1000009001200041048000000000000 60 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [66,81,84,96,99,120] hp0Cert_m49_60 = true := by rfl

def hp0Cert_m49_66 : List (List CertTree) :=
[[(K 0x6966605e5a514f4c4946454342403f)],[(B 0x5752514b4543423f 81 (P 0x5a5449403d) (K 0x5b584f493d))],[(X 0x847f5e5b78726a60584c464543403a3934 (LeafCert.neither [11,44] [(39,[(-40,1)])] [11,44] [[(11,1),(26,1),(39,-1),(54,-1),(59,-1),(77,-1),(87,1),(105,1)],[(39,1),(44,1),(54,1),(59,1),(72,1),(77,1)]] 0x21000840108000000000 1 [(-40,3)])),(X 0x7270605849464543403f3a393634 (LeafCert.neither [54,72] [(39,[(-60,-1),(-55,-1),(-45,2),(-30,-1)]),(21,[(-45,-1)]),(29,[(-60,1),(-55,1)]),(44,[(-60,-1)])] [54,72] [[(29,1),(39,-1),(44,-1),(47,1),(54,1),(57,-1),(77,-1),(87,1)],[(21,-1),(29,1),(39,-1),(47,1),(72,1),(80,-1),(87,1),(95,-1)]] 0 1 [(-60,-4),(-55,-1),(-45,5),(-30,-4)])),(B 0x886a5a433c373634333027 81 (B 0x585451494542 84 (P 0x4f4c) (P 0x4f4c)) (B 0x87848149 84 (X 0x7c725e524c4b LeafCert.inExtraK0) (K 0x5b54524c4542)))],[(B 0x7e5d4e3c3a3330 96 (P 0x4b) (P 0x5851)),(B 0x5d4e46453c31302d2a 96 (P 0x3f3a3937342e) (P 0x8760585149403934)),(P 0x5857524e4c4b42403f3d3c3a393733),(P 0x605e5d5b5755544e4b42403c3a393633302d)]]

theorem checkHp0_m49_66 : checkHp0Cert (-49) 0x1000009001200041048000000000000 66 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [81,84,96,99,120] hp0Cert_m49_66 = true := by rfl

def hp0Cert_m49_81 : List (List CertTree) :=
[[],[(P 0x5b5a58575554513f3d3a37363331302e2b2a)],[(K 0x72706a69605b5a555452493f3d3a39363431302e2b),(K 0x847863605d5b5a5857545251454342403a39363433302a)],[(P 0x675b584f4e4c494643403d3c3a393734),(B 0x5a524e4b43423d3c3a3734 99 (P 0x4c) (P 0x514f)),(P 0x4e4543)]]

theorem checkHp0_m49_81 : checkHp0Cert (-49) 0x1000009001200041048000000000000 81 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [84,96,99,120] hp0Cert_m49_81 = true := by rfl

def hp0Cert_m49_84 : List (List CertTree) :=
[[],[(K 0x69605b5a57555452514c4b4946454239)],[(P 0x585754514e4b46454342403f3c3a),(P 0x5b5a52514e4c4946454342403d3c3a)]]

theorem checkHp0_m49_84 : checkHp0Cert (-49) 0x1000009001200041048000000000000 84 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [96,99,120] hp0Cert_m49_84 = true := by rfl

def hp0Cert_m49_96 : List (List CertTree) :=
[[],[(P 0x5d555452514f4e4b4342403f3d3c3a)]]

theorem checkHp0_m49_96 : checkHp0Cert (-49) 0x1000009001200041048000000000000 96 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [99,120] hp0Cert_m49_96 = true := by rfl

def hp0Cert_m49_99 : List (List CertTree) :=
[[]]

theorem checkHp0_m49_99 : checkHp0Cert (-49) 0x1000009001200041048000000000000 99 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [120] hp0Cert_m49_99 = true := by rfl

def hp0Cert_m49_120 : List (List CertTree) :=
[]

theorem checkHp0_m49_120 : checkHp0Cert (-49) 0x1000009001200041048000000000000 120 (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) [] hp0Cert_m49_120 = true := by rfl

def treeCert_m49 : List (List (List CertTree)) := [hp0Cert_m49_51,hp0Cert_m49_54,hp0Cert_m49_60,hp0Cert_m49_66,hp0Cert_m49_81,hp0Cert_m49_84,hp0Cert_m49_96,hp0Cert_m49_99,hp0Cert_m49_120]

theorem checkTree_m49 : checkForSCert (-49) (inExtraK0 (-49)) (inExtra (-49)) (inLoss (-49)) treeCert_m49 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-49 : Int))) = 0x1000009001200041048000000000000 := by rfl
  have hA : (Nat.land 0x1000009001200041048000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1000009001200041048000000000000 = [51,54,60,66,81,84,96,99,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m49
  refine checkForSCertLoop_cons checkHp0_m49_51 ?_
  refine checkForSCertLoop_cons checkHp0_m49_54 ?_
  refine checkForSCertLoop_cons checkHp0_m49_60 ?_
  refine checkForSCertLoop_cons checkHp0_m49_66 ?_
  refine checkForSCertLoop_cons checkHp0_m49_81 ?_
  refine checkForSCertLoop_cons checkHp0_m49_84 ?_
  refine checkForSCertLoop_cons checkHp0_m49_96 ?_
  refine checkForSCertLoop_cons checkHp0_m49_99 ?_
  refine checkForSCertLoop_cons checkHp0_m49_120 ?_
  rfl

end Gk04
