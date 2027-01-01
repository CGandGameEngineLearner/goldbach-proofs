import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p8_9_24 : List CertTree :=
[(P 0x72706967)]

theorem checkHp1_p8_9_24 : checkKAll (8) (41) 9 24 (Nat.land 0x48009001040208048001200200 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_24 = true := by rfl

def hp1Cert_p8_9_39 : List CertTree :=
[(P 0x726c6a6967)]

theorem checkHp1_p8_9_39 : checkKAll (8) (56) 9 39 (Nat.land 0x48009001040208048001200200 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_39 = true := by rfl

def hp1Cert_p8_9_42 : List CertTree :=
[(P 0x7c76706c6a69675e),(P 0x6664),(P 0x788e75706d6a67645e5a57)]

theorem checkHp1_p8_9_42 : checkKAll (8) (59) 9 42 (Nat.land 0x48009001040208048001200200 (rangeMask 9 42)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_42 = true := by rfl

def hp1Cert_p8_9_51 : List CertTree :=
[(P 0x706d6a676664605e5d5b58),(P 0x706d6a6964),(P 0x6c6a676664605e5d5b58),(B 0x645e5b5a 24 (P 0x6a6957) (P 0x7b76706d6a63))]

theorem checkHp1_p8_9_51 : checkKAll (8) (68) 9 51 (Nat.land 0x48009001040208048001200200 (rangeMask 9 51)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_51 = true := by rfl

def hp1Cert_p8_9_57 : List CertTree :=
[(P 0x665e5b5a58574f),(P 0x6a67605e5d5a585755),(P 0x786d6a67645e5b5a58554b)]

theorem checkHp1_p8_9_57 : checkKAll (8) (74) 9 57 (Nat.land 0x48009001040208048001200200 (rangeMask 9 57)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_57 = true := by rfl

def hp1Cert_p8_9_66 : List CertTree :=
[(B 0x70675e5b58554f4e49 39 (P 0x75726d6c6a) (P 0x947c766d6a57)),(P 0x706d675e5b58575554),(P 0x6d6c6a5e5d5a5855),(P 0x706a69675e5b55),(P 0x706d675e5b58575554),(B 0x70675e5b58554f4c4b43 42 (B 0x785d5a 21 (P 0x45) (B 0x6a45 24 (B 0x76 39 D (B 0 51 (K 0) (P 0x48))) (P 0x51))) (P 0x695d5a))]

theorem checkHp1_p8_9_66 : checkKAll (8) (83) 9 66 (Nat.land 0x48009001040208048001200200 (rangeMask 9 66)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_66 = true := by rfl

def hp1Cert_p8_9_72 : List CertTree :=
[(B 0x5b584f4b494340 51 (B 0x7b736a67645e48 24 (P 0x57) (B 0 39 (B 0 42 (B 0 57 (P 0x42) (K 0)) (P 0x51)) (P 0x60))) (P 0x6a6766645748)),(P 0x6a675d5857),(P 0x6a675d5b5857),(P 0x5e5d5b584f4e4b49),(B 0x705e5b58554f4b4946433d3c 42 (P 0x786c6a67645a) (B 0x5a 57 (B 0x73694e 21 (P 0x3f) (B 0x603f 24 (B 0x67 39 D (B 0 51 (K 0) (P 0x48))) (P 0x42))) (P 0x6c6a694e)))]

theorem checkHp1_p8_9_72 : checkKAll (8) (89) 9 72 (Nat.land 0x48009001040208048001200200 (rangeMask 9 72)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_72 = true := by rfl

def hp1Cert_p8_9_84 : List CertTree :=
[(B 0x584f4c49484340 24 (P 0x6d6a67645e5b575242) (B 0x9f6742 57 (P 0x5e54514e) (B 0x735e 66 (P 0x575545) (P 0x7c786a6345)))),(B 0xab524943403d3a 66 (P 0x9c948d787069574c453c) (B 0x705e4c 39 (B 0x6db8585148 21 (P 0x7675675b) (B 0 51 (P 0xa39f947c73) (B 0x7c 42 (P 0x5b57544b) (B 0x7554 57 (P 0x45) (X 0 LeafCert.inExtraK0))))) (B 0xb86d51 21 (B 0x93766a665b58 42 D (B 0 51 D (P 0x54))) (B 0x60 51 (P 0x7367665857) (B 0 57 (P 0x5845) (B 0x63 42 (P 0x5b5857544b) (X 0x54 (LeafCert.neither [51,66] [(50,[(-34,1)]),(35,[(-49,1),(-33,-1),(-19,-1)]),(5,[(-49,1)]),(21,[(-33,1)])] [51,66] [[(5,1),(35,-1),(50,1),(51,1),(81,-1),(96,1)],[(5,1),(21,1),(50,1),(65,-1),(66,1),(80,1),(81,-1),(96,1)]] 0 1 [(-49,1),(-34,-1),(-33,-2),(-19,-2)])))))))),(B 0xa9a3a2766f6d66615e49 21 D (B 0x60 42 (P 0x7572) (B 0x72 51 D (K 0)))),(P 0x7c7b756d69646357),(P 0x7c7b756d69646357),(P 0x5a58554c),(B 0xa3694c4948 57 (P 0x63605da9a6947355) (P 0x5ba29c7355)),(P 0x6c605d5b58514b49484340)]

theorem checkHp1_p8_9_84 : checkKAll (8) (101) 9 84 (Nat.land 0x48009001040208048001200200 (rangeMask 9 84)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_84 = true := by rfl

def hp1Cert_p8_9_87 : List CertTree :=
[(B 0x5b55544f 66 (B 0x706957 42 (P 0x63) (P 0x6f)) (P 0x5e57)),(P 0x5d58575451),(P 0x5d58575451),(B 0x494845 24 (P 0x58575552514e) (B 0 66 (P 0x585755) (B 0x57 72 (P 0x6a696658514e) (B 0x58 39 (P 0x8b7c755551) (B 0 57 (P 0x69605e5d5551) (B 0xa99f605e 51 (B 0x6c66 21 (P 0x4e) (P 0x4c)) (P 0x6d6c66)))))))]

theorem checkHp1_p8_9_87 : checkKAll (8) (104) 9 87 (Nat.land 0x48009001040208048001200200 (rangeMask 9 87)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_87 = true := by rfl

def t_p8_9_99_0 : CertTree := (B 0x5d514e4542 39 (B 0x544c4948 42 D (P 0x947561)) (B 0 42 (B 0xb1a561 51 (P 0x5b584c) (P 0xa39f75)) (B 0 66 (P 0x5e5a55) (B 0xb155 51 (P 0x7c75584c) (B 0 57 (P 0x6d695e) (B 0 72 (P 0x9a7867aea27c64) (P 0x8b787364)))))))
theorem ct_p8_9_99_0 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 21 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_99_0 = true := by rfl
def t_p8_9_99_1 : CertTree := (B 0x433d3a393433 21 (B 0x4e4c494540 39 (P 0x676661605b573f) (P 0x706d5e54b296665b5752)) (B 0x4540 72 (B 0x7364605d54514e4c493c 39 D (B 0 42 D (B 0 51 (B 0 57 (B 0 66 (P 0x5a) (K 0)) (P 0x63)) (P 0x78)))) (B 0x4f 39 (B 0xa267b8b261605751493f 51 D (P 0x75887c)) (B 0xb25857b16652 42 (P 0x7c75694c) (B 0 66 (B 0x70544c 51 (B 0x51 57 (K 0) (P 0x5d)) (P 0x7c7b60)) (P 0x7c706d67544c))))))
theorem ct_p8_9_99_1 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 24 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_99_1 = true := by rfl
def t_p8_9_99_2 : CertTree := (B 0x6f524f 21 D (B 0 24 (P 0x585451) (B 0x756766605451 51 (P 0x57) (B 0 57 D (B 0 42 (B 0 66 (P 0x6a) (P 0x4c)) (B 0 66 (P 0x4c) (X 0 LeafCert.inExtraK0)))))))
theorem ct_p8_9_99_2 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 39 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_99_2 = true := by rfl
def t_p8_9_99_3 : CertTree := (B 0x705a 21 (P 0x4e4945) (B 0xa29d756a544f4945 24 (P 0x8d7b76554c) (P 0x9c7b76554c)))
theorem ct_p8_9_99_3 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 42 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_99_3 = true := by rfl
def t_p8_9_99_4 : CertTree := (B 0x705a 21 (P 0x4e4945) (B 0xa26a544f4945 24 (B 0x7b4c43 51 (P 0xa58d847c) (P 0x8e72)) (B 0x7b4c43 51 (P 0x9c8d847c) (P 0x8e72))))
theorem ct_p8_9_99_4 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 66 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_99_4 = true := by rfl
def t_p8_9_99_5 : CertTree := (P 0x51)
theorem ct_p8_9_99_5 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 72 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_99_5 = true := by rfl
def t_p8_9_99_6 : CertTree := (B 0x433d3a39363433 21 (B 0x4e4c494540 39 (P 0x75706d665e5b5752) (B 0xb2a99f6660573f 72 (P 0x5d58) (B 0x544f 42 (P 0x70) (B 0 51 D (B 0 57 (P 0x73) (P 0x64)))))) (B 0x4540 72 (B 0x7364605d54514e4c493c 39 D (P 0x57)) (B 0x4f 39 (B 0x6f52 51 (P 0xa3a27566605e5d5449) (B 0xa69d9c7c60 42 (P 0xa3a2947648) (B 0 57 (P 0x58575549) (B 0 66 (P 0x5a584c48) (X 0 LeafCert.inExtraK0))))) (B 0xb8b26660585751493f 57 (P 0x73725b4c) (B 0 51 (B 0x5d5b4c 42 (B 0 66 (K 0) (P 0x54)) (P 0x63)) (P 0x7c72675d))))))
theorem ct_p8_9_99_6 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 84 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_99_6 = true := by rfl
def t_p8_9_99_7 : CertTree := (B 0x5d4e4542 39 (P 0x605b54514c4948) (B 0 24 (P 0x6f6454aba9a56c52) (B 0 84 (B 0x4c43 72 (P 0x696766636054) (B 0xa3635b5854514f 42 D (B 0 66 D (P 0x55)))) (P 0xaba56c57514c4843))))
theorem ct_p8_9_99_7 : checkOneKTree (8) (116) 9 99 0x8009001040208048001200200 0x8000000000000000000000200 0x20190c325860a4c908964204800 87 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_99_7 = true := by rfl
def hp1Cert_p8_9_99 : List CertTree := [t_p8_9_99_0,t_p8_9_99_1,t_p8_9_99_2,t_p8_9_99_3,t_p8_9_99_4,t_p8_9_99_5,t_p8_9_99_6,t_p8_9_99_7]

theorem checkHp1_p8_9_99 : checkKAll (8) (116) 9 99 (Nat.land 0x48009001040208048001200200 (rangeMask 9 99)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_99 = true := by
  have hPc : (Nat.land 0x48009001040208048001200200 (rangeMask 9 99)) = 0x8009001040208048001200200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) = 0x8000000000000000000000200 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (8))))) = 0x20190c325860a4c908964204800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p8_9_99
  refine checkKAll_of_dirs (cs1 := [t_p8_9_99_4,t_p8_9_99_5,t_p8_9_99_6,t_p8_9_99_7]) (aBits := [21,24,39,42,51]) (bBits := [57,66,72,84,87]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p8_9_99_0 ?_; refine checkKDirList_cons_tree ct_p8_9_99_1 ?_; refine checkKDirList_cons_tree ct_p8_9_99_2 ?_; refine checkKDirList_cons_tree ct_p8_9_99_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p8_9_99_4 ?_; refine checkKDirList_cons_tree ct_p8_9_99_5 ?_; refine checkKDirList_cons_tree ct_p8_9_99_6 ?_; refine checkKDirList_cons_tree ct_p8_9_99_7 ?_; rfl

def t_p8_9_102_0 : CertTree := (B 0x4f4643403d3a34312e2d2b2a 87 (P 0x575554514e48ca3c) (B 0x55 24 (P 0x54514e49483024) (B 0x49 84 (B 0x4c48393627 57 (P 0x675e5b584e) (B 0x674e 39 (P 0x706a5e58) (P 0x8a7c7675))) (B 0x704c 66 (B 0x5e39 42 (B 0x9f7b7636 39 (P 0x5751) (P 0x827c)) (P 0x94908e8b7b5b36)) (B 0x5e5b585739 57 (P 0x42) (B 0x764e 39 (B 0x60 51 (B 0 42 (B 0x5136 72 (P 0x33) (X 0 LeafCert.inExtraK0)) (B 0x5136 72 (K 0) (P 0x33))) (P 0x48)) (P 0x6660)))))))
theorem ct_p8_9_102_0 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 21 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_102_0 = true := by rfl
def t_p8_9_102_1 : CertTree := (B 0x4f484643403d3a39363431 66 (P 0x877b78705a45) (B 0x45 39 (P 0x6d6a5e5b584c49) (B 0 72 (P 0x5e5b584c493f) (B 0xb160583f 57 (P 0x54514e) (P 0x726f6a51)))))
theorem ct_p8_9_102_1 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 24 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_102_1 = true := by rfl
def t_p8_9_102_2 : CertTree := (B 0x645e5b554f4c494643403d3a34 42 (B 0x6736 24 D (B 0x9a6f 51 (P 0x3f) (B 0 57 D (B 0 66 (P 0x39) (X 0 LeafCert.inExtraK0))))) (P 0x6a36))
theorem ct_p8_9_102_2 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 39 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_102_2 = true := by rfl
def t_p8_9_102_3 : CertTree := (B 0x554f4c4643403d3a 39 (P 0x67645e49) (B 0 57 (B 0x9f6fa69d6760 24 (B 0 51 (B 0x483f 66 (K 0) (P 0x39)) (B 0x483f 66 (P 0x39) (K 0))) (P 0x45)) (P 0x9f7667)))
theorem ct_p8_9_102_3 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 42 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_102_3 = true := by rfl
def t_p8_9_102_4 : CertTree := (P 0x554c4b484340)
theorem ct_p8_9_102_4 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 51 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_9_102_4 = true := by rfl
def t_p8_9_102_5 : CertTree := (P 0x5b4f4e48464543)
theorem ct_p8_9_102_5 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 57 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_102_5 = true := by rfl
def t_p8_9_102_6 : CertTree := (B 0x7b5e5b5a4f4c46433d3a 24 (B 0x4e49 39 D (B 0x7854 51 (B 0 57 (P 0x42) (K 0)) (P 0x3f))) (P 0x4e49))
theorem ct_p8_9_102_6 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 66 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_102_6 = true := by rfl
def t_p8_9_102_7 : CertTree := (B 0x645e5b554f4c494643403d3a34 42 (P 0x756736) (P 0x6a36))
theorem ct_p8_9_102_7 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 72 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_102_7 = true := by rfl
def t_p8_9_102_8 : CertTree := (B 0x4f4c484643403d3a393634 66 (P 0x70695a57) (B 0x665e5745 24 D (B 0x49 51 (P 0x4b) (P 0x8e756d))))
theorem ct_p8_9_102_8 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 84 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_102_8 = true := by rfl
def t_p8_9_102_9 : CertTree := (B 0x4f484643403d3a39363431 51 (P 0x64514b) (B 0 66 (P 0x73705a) (B 0 84 (P 0x5e574c4533) (P 0x6d5e544c4533))))
theorem ct_p8_9_102_9 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 87 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_102_9 = true := by rfl
def t_p8_9_102_10 : CertTree := (B 0x4f43403d3a391b 21 (B 0x463f 51 (P 0x645e5b58554c49) (B 0 87 (B 0x4e484542 24 (B 0x49 39 D (B 0 57 (P 0x55) (B 0 66 (P 0x6d55) (B 0 42 (P 0x5e55) (B 0 72 D (B 0 84 (P 0x55544c) (X 0 (LeafCert.neither [47,39] [(54,[(-45,1)])] [47,39] [[(47,1),(50,-1),(54,-1),(57,1),(59,1),(65,-1),(66,-1),(72,1)],[(39,1),(51,1),(54,1),(65,1),(77,1),(80,1)]] 0x120020048008000000000 1 [])))))))) (P 0x63555451)) (B 0x554e 72 (P 0x5d5b584c49) (B 0x645d 24 (P 0x54494842) (B 0x4942 84 (B 0x4c 39 D (P 0x5451)) (P 0x574845)))))) (B 0x554e463f 51 (P 0x6c645d) (P 0x605754b8b5b264)))
theorem ct_p8_9_102_10 : checkOneKTree (8) (119) 9 102 0x48009001040208048001200200 0x40000000000000000000000200 0x300a0190c325860a4c908964204824 99 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_9_102_10 = true := by rfl
def hp1Cert_p8_9_102 : List CertTree := [t_p8_9_102_0,t_p8_9_102_1,t_p8_9_102_2,t_p8_9_102_3,t_p8_9_102_4,t_p8_9_102_5,t_p8_9_102_6,t_p8_9_102_7,t_p8_9_102_8,t_p8_9_102_9,t_p8_9_102_10]

theorem checkHp1_p8_9_102 : checkKAll (8) (119) 9 102 (Nat.land 0x48009001040208048001200200 (rangeMask 9 102)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_9_102 = true := by
  have hPc : (Nat.land 0x48009001040208048001200200 (rangeMask 9 102)) = 0x48009001040208048001200200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) = 0x40000000000000000000000200 := by rfl
  have hRem : (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (8))))) = 0x300a0190c325860a4c908964204824 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p8_9_102
  refine checkKAll_of_dirs (cs1 := [t_p8_9_102_5,t_p8_9_102_6,t_p8_9_102_7,t_p8_9_102_8,t_p8_9_102_9,t_p8_9_102_10]) (aBits := [21,24,39,42,51]) (bBits := [57,66,72,84,87,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p8_9_102_0 ?_; refine checkKDirList_cons_tree ct_p8_9_102_1 ?_; refine checkKDirList_cons_tree ct_p8_9_102_2 ?_; refine checkKDirList_cons_tree ct_p8_9_102_3 ?_; refine checkKDirList_cons_tree ct_p8_9_102_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_p8_9_102_5 ?_; refine checkKDirList_cons_tree ct_p8_9_102_6 ?_; refine checkKDirList_cons_tree ct_p8_9_102_7 ?_; refine checkKDirList_cons_tree ct_p8_9_102_8 ?_; refine checkKDirList_cons_tree ct_p8_9_102_9 ?_; refine checkKDirList_cons_tree ct_p8_9_102_10 ?_; rfl

def hp0Cert_p8_9 : List (List CertTree) := [hp1Cert_p8_9_24,hp1Cert_p8_9_39,hp1Cert_p8_9_42,hp1Cert_p8_9_51,hp1Cert_p8_9_57,hp1Cert_p8_9_66,hp1Cert_p8_9_72,hp1Cert_p8_9_84,hp1Cert_p8_9_87,hp1Cert_p8_9_99,hp1Cert_p8_9_102]

theorem checkHp0_p8_9 : checkHp0Cert (8) 0x48009001040208048001200200 9 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [21,24,39,42,51,57,66,72,84,87,99,102] hp0Cert_p8_9 = true := by
  unfold hp0Cert_p8_9
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_9_102 ?_
  rfl

def hp1Cert_p8_21_24 : List CertTree :=
[]

theorem checkHp1_p8_21_24 : checkKAll (8) (53) 21 24 (Nat.land 0x48009001040208048001200200 (rangeMask 21 24)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_24 = true := by rfl

def hp1Cert_p8_21_39 : List CertTree :=
[(P 0x757372706f6c6a6966645d5b)]

theorem checkHp1_p8_21_39 : checkKAll (8) (68) 21 39 (Nat.land 0x48009001040208048001200200 (rangeMask 21 39)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_39 = true := by rfl

def hp1Cert_p8_21_42 : List CertTree :=
[(P 0x75726f6d6a69676663),(P 0x7675736f6d6a6963)]

theorem checkHp1_p8_21_42 : checkKAll (8) (71) 21 42 (Nat.land 0x48009001040208048001200200 (rangeMask 21 42)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_42 = true := by rfl

def hp1Cert_p8_21_51 : List CertTree :=
[(B 0x736a6764 39 (P 0x6663) (B 0x756f63 42 D (P 0x72605d))),(P 0x7b7675736d6a6764)]

theorem checkHp1_p8_21_51 : checkKAll (8) (80) 21 51 (Nat.land 0x48009001040208048001200200 (rangeMask 21 51)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_51 = true := by rfl

def hp1Cert_p8_21_57 : List CertTree :=
[(P 0x8e6f6a67645e5b5a),(P 0x7876726f6a6763605e5d5b5a),(P 0x6f6c947c7876736d6a67645e514f4e4c)]

theorem checkHp1_p8_21_57 : checkKAll (8) (86) 21 57 (Nat.land 0x48009001040208048001200200 (rangeMask 21 57)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 57)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 57)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_57 = true := by rfl

def hp1Cert_p8_21_66 : List CertTree :=
[(P 0x7573706d6a6766645e5b58554f49),(P 0x6d676463605b),(P 0x706a6663605e5d5b),(P 0x6966),(B 0x76736d6a67645e5b55514f 42 (P 0x5d5a) D)]

theorem checkHp1_p8_21_66 : checkKAll (8) (95) 21 66 (Nat.land 0x48009001040208048001200200 (rangeMask 21 66)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_66 = true := by rfl

def hp1Cert_p8_21_72 : List CertTree :=
[(B 0x645b5855524f4c4b49 66 (P 0x8e706d6a6645) (B 0x906d45 51 (P 0x847b736757) (B 0x73676657 42 (P 0x54) (P 0x6f5d)))),(P 0x676361605b55),(P 0x7b7573726a696463605b5855514f4c),(B 0x7c6f67645e5d5b58514f4e4c49 51 (B 0x7363 42 (P 0x69) D) (P 0x78737263)),(B 0x5b58554f4942403f 42 (B 0 39 (P 0x78767573706a676461) (P 0x8e827c7b7066605a514b48)) D)]

theorem checkHp1_p8_21_72 : checkKAll (8) (101) 21 72 (Nat.land 0x48009001040208048001200200 (rangeMask 21 72)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_72 = true := by rfl

def hp1Cert_p8_21_84 : List CertTree :=
[(P 0x645e5d5b585251),(P 0x736d6c6a67645e5b58554f4e4c49),(P 0x67615b5855),(P 0x6764605d5b55),(P 0x907876706f69645b5a58),(P 0x736d6c6a67645e5b58554f4e4c49),(B 0x645d5b585554 57 D (B 0x6760 39 (P 0x5e) (B 0 66 (P 0x57) (P 0x5e57))))]

theorem checkHp1_p8_21_84 : checkKAll (8) (113) 21 84 (Nat.land 0x48009001040208048001200200 (rangeMask 21 84)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_84 = true := by rfl

def hp1Cert_p8_21_87 : List CertTree :=
[(B 0x5e5b585755524f4c49484643403a3633 57 (P 0x6f6d6a6764) (B 0xa66f4e 66 (B 0x66 42 (P 0x63) (P 0x78)) (P 0x6766))),(B 0xab70615d5a4e4946 24 (P 0x665b) (P 0x887c7b78766a585445)),(B 0x705d5a4f4e4946 24 (P 0x665b) D),(B 0x4e4940 24 (B 0x4f4c45 39 (P 0x766766a29f9c6f6c61) (P 0x605d575552513f)) (B 0x584f4c45 39 (P 0x5755523f) (B 0x6c5b 42 (B 0x54 66 (P 0x78757269665542) (B 0xa56a42 51 (P 0x66645e) (P 0x8d7c767572))) D))),(B 0x554f4c494643403633 42 (P 0x73726f9693908d7670a29f9c61) (B 0 57 (P 0xaca29f90706f64) (B 0x4e 66 (P 0x6cb59f96937c7b736a5e5a58) (B 0 39 (B 0x9f756d5e5848 51 D (P 0xa97c766657)) (P 0x6c6764a29f9d8d766f5e48)))))]

theorem checkHp1_p8_21_87 : checkKAll (8) (116) 21 87 (Nat.land 0x48009001040208048001200200 (rangeMask 21 87)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_87 = true := by rfl

def hp1Cert_p8_21_99 : List CertTree :=
[(B 0xab524946403d3a3937342827 42 (B 0xae9c706136 51 (B 0x6d6a675855 87 (P 0x732d) (P 0x732d)) (B 0 72 (B 0x6d6a675855 66 (P 0x73696642) (P 0x737242)) (B 0 39 (B 0x54 84 (P 0x736a69665748) (P 0x4e33)) (P 0x605d57)))) (B 0x4836 39 (B 0x9666aea575 87 (P 0x726a5e5b582d) (B 0x2d 84 (P 0x6f5e5b30) (P 0x5d513330))) (B 0 84 (B 0x5e4e33 87 (B 0xa35b585551 51 D (P 0x67)) (P 0xae5b58555451)) (B 0x5e57 66 (B 0x7b6c6a665b4c 57 (B 0x6d45 87 (P 0x51) (P 0x6f)) (P 0x694e)) (B 0x64aea56642 87 (P 0x635b58302d) (B 0x5b302d 57 (P 0x4b45) (P 0x6c6a6045))))))),(B 0x5b58554f4e4c49 42 D (P 0x7675615e)),(B 0x615e5b58554f4c4946403d3a3937 57 (P 0x76736f6d5a4b) (P 0x6f5a4b45)),(P 0x5855514f4c49484640),(P 0x4b494846),(P 0x5e5755514f4e4c494846),(P 0x5b5855),(B 0x58554f4c4946403d393734 66 (P 0x70675e5b4e42) (B 0x4e42 51 (P 0xa997756d6766645e5b) (B 0x3f 39 (P 0x756d5e5b544833) (B 0x5b48 72 (P 0x6c6a6754513c) (P 0x8d7675726c51))))),(B 0x554f4c4946403d3a3934 39 (B 0x4e4833 42 (P 0x57) (B 0x9c61 72 (P 0x57) (B 0x645d 51 (P 0x54) (P 0x857c)))) (B 0x48 57 (P 0x8b7c7b7876736a67645e58) (B 0 66 (B 0x5b57 42 (P 0x766f5a42) (P 0x706f5a36)) (B 0x58574e 42 (P 0x73706f6764615a) (B 0x9f736f67644236 72 D (P 0x5e5d))))))]

theorem checkHp1_p8_21_99 : checkKAll (8) (128) 21 99 (Nat.land 0x48009001040208048001200200 (rangeMask 21 99)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 99)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_99 = true := by rfl

def t_p8_21_102_0 : CertTree := (B 0xae524f46403d3a3937312d2b 87 (P 0x58575554514e3c30) (B 0x5530 72 (B 0x73645849 57 (P 0xb8906f6d675b) (B 0 66 (P 0x66604e4845) (B 0x6d4e48 39 (P 0x5d5142) (P 0x6f6a6763)))) (B 0x42 51 (P 0xa39378736a645849) (B 0x643f 42 (B 0xb18778675d57 39 (B 0x63 66 (P 0x48) (B 0x70 57 D (B 0 84 (K 0) (P 0x33)))) (P 0x6f63)) (B 0xb15e5d 57 (B 0x6f67 66 (P 0x6a665a4e) (P 0x604e45)) (P 0x676057b2ac6f))))))
theorem ct_p8_21_102_0 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 24 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_21_102_0 = true := by rfl
def t_p8_21_102_1 : CertTree := (B 0x5546403a37 24 (P 0x6a665e5b58574f4e4c494845) (B 0x64584f4c4948 42 (P 0x6f6d6a67615e4236) (B 0x6a5e36 51 (B 0x665b 72 (P 0x67513f) (P 0x4b3f)) (B 0x66 72 (P 0x4b3f) (B 0x513f 66 (B 0x57 57 (P 0x726d5b4e) (P 0x45)) (B 0x57 57 (P 0x45) (P 0x6d605b4e)))))))
theorem ct_p8_21_102_1 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 39 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_21_102_1 = true := by rfl
def t_p8_21_102_2 : CertTree := (B 0x5546403a37 24 (B 0xab61524e494539 39 D (P 0x48)) (B 0x4f4942 39 (P 0x48) (B 0x9f70614c 51 (B 0x9d907b7564 72 (P 0x5e4b453f) (B 0x58544b 57 D (B 0 66 D (X 0 LeafCert.inExtraK0)))) (B 0xaf7c7675 72 (P 0x6a69645d54) (P 0x5d543f)))))
theorem ct_p8_21_102_2 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 42 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_21_102_2 = true := by rfl
def t_p8_21_102_3 : CertTree := (B 0x64554b494640 24 (P 0xa69f90755dab939178735852) (P 0x91787358544f42))
theorem ct_p8_21_102_3 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 51 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_21_102_3 = true := by rfl
def t_p8_21_102_4 : CertTree := (P 0x969073705546)
theorem ct_p8_21_102_4 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 57 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_21_102_4 = true := by rfl
def t_p8_21_102_5 : CertTree := (P 0x9673705546)
theorem ct_p8_21_102_5 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 66 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_21_102_5 = true := by rfl
def t_p8_21_102_6 : CertTree := (B 0x64554b494640 24 (B 0x9c6ab85dab939178735852 39 D (P 0x54)) (P 0x91787358544f42))
theorem ct_p8_21_102_6 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 72 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_21_102_6 = true := by rfl
def t_p8_21_102_7 : CertTree := (B 0x5546403a37 24 (P 0x6ab5b267645e5b58574f4e4c49) (B 0x64584f4c4948 42 (B 0x7b76706d67615e4236 66 D (P 0x66)) (B 0x6a5e4236 51 (B 0x665b 72 (P 0x67513f) (P 0x4b3f)) (B 0x66 72 (P 0x4b3f) (B 0x513f 66 (B 0x57 57 (P 0x45) (P 0x6960)) (B 0x57 57 (X 0x7b766d LeafCert.inExtraK0) (P 0x45)))))))
theorem ct_p8_21_102_7 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 84 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_21_102_7 = true := by rfl
def t_p8_21_102_8 : CertTree := (B 0x4e46 42 (B 0x9d7564615a55544b 39 D (P 0x605b)) (B 0 57 (B 0x7c605dab8b7055 66 (P 0x64) (P 0x695a)) (B 0 66 (P 0x9a96908b7b705a55) (B 0x5a 51 (B 0x9a7c6f6c5d55 72 (P 0x736354) (P 0x696354)) (B 0 72 (P 0x6d6a695d55) (P 0x7c78736c6a))))))
theorem ct_p8_21_102_8 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 87 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_21_102_8 = true := by rfl
def t_p8_21_102_9 : CertTree := (B 0xb54f484627 87 (P 0x5a58575554514e) (B 0x554e 39 (P 0x605d5a5751) (B 0x57 84 (P 0x765eb1ae5b5851) (B 0x51 42 (P 0x5d5b5a54) (B 0xae5a 66 (P 0x766649) (P 0x979666))))))
theorem ct_p8_21_102_9 : checkOneKTree (8) (131) 21 102 0x48009001040208048001200000 0x40000000000000000000200000 0x300a0190c325860a4c908944024000 99 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_21_102_9 = true := by rfl
def hp1Cert_p8_21_102 : List CertTree := [t_p8_21_102_0,t_p8_21_102_1,t_p8_21_102_2,t_p8_21_102_3,t_p8_21_102_4,t_p8_21_102_5,t_p8_21_102_6,t_p8_21_102_7,t_p8_21_102_8,t_p8_21_102_9]

theorem checkHp1_p8_21_102 : checkKAll (8) (131) 21 102 (Nat.land 0x48009001040208048001200200 (rangeMask 21 102)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_21_102 = true := by
  have hPc : (Nat.land 0x48009001040208048001200200 (rangeMask 21 102)) = 0x48009001040208048001200000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) = 0x40000000000000000000200000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (8))))) = 0x300a0190c325860a4c908944024000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p8_21_102
  refine checkKAll_of_dirs (cs1 := [t_p8_21_102_5,t_p8_21_102_6,t_p8_21_102_7,t_p8_21_102_8,t_p8_21_102_9]) (aBits := [24,39,42,51,57]) (bBits := [66,72,84,87,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p8_21_102_0 ?_; refine checkKDirList_cons_tree ct_p8_21_102_1 ?_; refine checkKDirList_cons_tree ct_p8_21_102_2 ?_; refine checkKDirList_cons_tree ct_p8_21_102_3 ?_; refine checkKDirList_cons_tree ct_p8_21_102_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_p8_21_102_5 ?_; refine checkKDirList_cons_tree ct_p8_21_102_6 ?_; refine checkKDirList_cons_tree ct_p8_21_102_7 ?_; refine checkKDirList_cons_tree ct_p8_21_102_8 ?_; refine checkKDirList_cons_tree ct_p8_21_102_9 ?_; rfl

def hp0Cert_p8_21 : List (List CertTree) := [hp1Cert_p8_21_24,hp1Cert_p8_21_39,hp1Cert_p8_21_42,hp1Cert_p8_21_51,hp1Cert_p8_21_57,hp1Cert_p8_21_66,hp1Cert_p8_21_72,hp1Cert_p8_21_84,hp1Cert_p8_21_87,hp1Cert_p8_21_99,hp1Cert_p8_21_102]

theorem checkHp0_p8_21 : checkHp0Cert (8) 0x48009001040208048001200200 21 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [24,39,42,51,57,66,72,84,87,99,102] hp0Cert_p8_21 = true := by
  unfold hp0Cert_p8_21
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_21_102 ?_
  rfl

def hp1Cert_p8_24_39 : List CertTree :=
[]

theorem checkHp1_p8_24_39 : checkKAll (8) (71) 24 39 (Nat.land 0x48009001040208048001200200 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_39 = true := by rfl

def hp1Cert_p8_24_42 : List CertTree :=
[(P 0x767572706f6d6c696664635e5d5a5857)]

theorem checkHp1_p8_24_42 : checkKAll (8) (74) 24 42 (Nat.land 0x48009001040208048001200200 (rangeMask 24 42)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_42 = true := by rfl

def hp1Cert_p8_24_51 : List CertTree :=
[(P 0x978b7c7b726d6c696766645d5b58),(B 0x766d6a645b5a5852 39 (P 0x8b887c7b75696654) (K 0x8e7c7b75725754))]

theorem checkHp1_p8_24_51 : checkKAll (8) (83) 24 51 (Nat.land 0x48009001040208048001200200 (rangeMask 24 51)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_51 = true := by rfl

def hp1Cert_p8_24_57 : List CertTree :=
[(P 0x5452),(P 0x5452),(B 0x786d6a675e5d55524f4e4c4b49 42 (P 0x7b75695a) (B 0x6c695a 39 (P 0x5451) (X 0x6351 (LeafCert.neither [2,17] [] [2,17] [[(2,1),(29,1),(35,1),(54,1),(81,1),(87,1)],[(17,1),(39,1),(44,1),(50,1),(66,1),(72,1)]] 0x8201040044108820020004 1 []))))]

theorem checkHp1_p8_24_57 : checkKAll (8) (89) 24 57 (Nat.land 0x48009001040208048001200200 (rangeMask 24 57)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_57 = true := by rfl

def hp1Cert_p8_24_66 : List CertTree :=
[(P 0x887f7c76706f6d67665e5d5b585755524c49),(B 0x9c78767066645855 39 (P 0x69605a) (K 0x756d6c6960)),(B 0x887c76706d6766605e5d5b585755524c49 42 (P 0x4b) (K 0x51)),(B 0x736655524c494543 42 (B 0x4b 51 (B 0 39 (K 0x8e887c75705d5448) (P 0x8e7c7675726d69605e5d5b57)) (B 0x7c7ba08d7670696764 39 (P 0x54) (P 0x60545148))) (B 0x4b 39 (B 0xa09793917b7675706f6d5e 51 (P 0x48) (P 0x54)) (B 0x76 51 (K 0x7c72696763605e5b5754) (X 0x7b726967635448 (LeafCert.neither [17,2,35] [(59,[(-40,-1),(-31,1)]),(21,[(-40,-1)])] [17,2,35] [[(17,1),(39,1),(50,1),(59,1),(72,1),(81,1)],[(2,1),(21,-1),(26,1),(30,1),(44,1),(59,1),(72,1),(77,-1),(87,1),(96,1)],[(21,1),(26,-1),(30,-1),(35,1),(54,1),(59,-1),(72,-1),(77,1)]] 0x1008201000844108800020004 1 [])))))]

theorem checkHp1_p8_24_66 : checkKAll (8) (98) 24 66 (Nat.land 0x48009001040208048001200200 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_66 = true := by rfl

def hp1Cert_p8_24_72 : List CertTree :=
[(P 0x6c666360),(B 0x70646158 39 (P 0x60) (B 0x907c7663 51 (K 0x5d57) (K 0x5d57))),(B 0x756d64605d58 39 D (K 0x7863)),(P 0x6c666360),(B 0x66645e58524f4e4c4b 51 (B 0x6d6a675d 42 D (B 0x54 39 (B 0 57 (K 0) (P 0x51)) (P 0x57))) (B 0x6c5d 39 D (B 0x6d 57 D (B 0x63 42 (K 0x6054) (K 0x6054)))))]

theorem checkHp1_p8_24_72 : checkKAll (8) (104) 24 72 (Nat.land 0x48009001040208048001200200 (rangeMask 24 72)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_72 = true := by rfl

def hp1Cert_p8_24_84 : List CertTree :=
[(B 0x6f61524f494843 66 (B 0x76675e5baea26657 42 (P 0x9a7c6942) (B 0x7c7b6d54 51 (B 0 57 (K 0) (P 0x4b)) (P 0x5d))) (B 0 57 (B 0x7c6d5eaea39f766a6658 42 (P 0x5442) (P 0x5a42)) (B 0xa376 51 (P 0x63605d5b58554b) (B 0x63a99a8d7c5d 42 (P 0x5e5a4c) (X 0x4c LeafCert.inExtraK0))))),(P 0x72977c76857b78706a605a585754524f494843),(P 0x60),(P 0x60),(B 0x7b706a66605a58575452494843 51 (P 0x88847c635d) (P 0x887c)),(B 0x6c5451 39 (P 0x786763605b585752) (B 0x605b5752 51 (P 0x7c7b7558) (B 0x73a2967b 42 (P 0x786a) (P 0x827c))))]

theorem checkHp1_p8_24_84 : checkKAll (8) (116) 24 84 (Nat.land 0x48009001040208048001200200 (rangeMask 24 84)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_84 = true := by rfl

def hp1Cert_p8_24_87 : List CertTree :=
[(B 0x6f67645e5b5855524f4c4943403d3c37 42 (P 0x36) (B 0x756a60 57 (P 0x42) (P 0x88877c7876))),(P 0x7675635d),(B 0x6d645b52514f4c4b49484340 39 (P 0x4e) (B 0x736c58544e 57 D (K 0x45))),(P 0x6c6a67635e575554524f),(B 0x665e5b55524c4943403d3c 57 (P 0x736a514e4842) (B 0x5145 39 (P 0x78756f6d675d5857) (B 0x766d675d584e 51 (K 0x483f) (K 0x483f)))),(B 0x67645e5b5855524f4c4943403d3c37 42 (P 0x4236) (B 0x6a60 57 (P 0x5145) (P 0x42))),(B 0x5d57555452514f4e362a 51 (P 0x736c64) (P 0x6f9a976664))]

theorem checkHp1_p8_24_87 : checkKAll (8) (119) 24 87 (Nat.land 0x48009001040208048001200200 (rangeMask 24 87)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_87 = true := by rfl

def t_p8_24_99_0 : CertTree := (B 0x6f52433a3934 42 (P 0x616057544f4b48423f3d36) (B 0x4f423d 66 (B 0x675b4cb1a966605e58573f 57 D (P 0x5a)) (B 0 57 (P 0x75726d6c6966605e5a58573f) (B 0xb2a99c766d4c 51 (P 0x6766635b585549) (B 0x6c 72 (P 0x544946) (X 0x5b (LeafCert.neither [14,66,80] [(65,[(-33,-1)]),(51,[(-19,-1)]),(21,[(-48,1)]),(35,[(-34,1)])] [14,66,80] [[(14,1),(29,1),(44,-1),(57,1),(72,1),(74,1),(87,-1),(117,1)],[(21,1),(51,-1),(65,1),(66,1),(95,-1),(110,1)],[(35,1),(51,1),(65,-1),(80,1),(81,-1),(96,1)]] 0 1 [(-34,-1),(-33,-2),(-19,-1)])))))))
theorem ct_p8_24_99_0 : checkOneKTree (8) (131) 24 99 0x8009001040208048001000000 0x8000000000000000001000000 0x30420190c325860a4c908864224000 39 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_24_99_0 = true := by rfl
def t_p8_24_99_1 : CertTree := (B 0xab6152494543 39 (P 0x7c75706a5b574c48) (B 0x755748 66 (P 0x6d5eae96787670) (B 0x7670 57 (P 0x5e5b5a514c) (P 0x6d6a9678514c))))
theorem ct_p8_24_99_1 : checkOneKTree (8) (131) 24 99 0x8009001040208048001000000 0x8000000000000000001000000 0x30420190c325860a4c908864224000 42 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_24_99_1 = true := by rfl
def t_p8_24_99_2 : CertTree := (B 0x9c7b6a5a55524f4e49 39 D (P 0x937657))
theorem ct_p8_24_99_2 : checkOneKTree (8) (131) 24 99 0x8009001040208048001000000 0x8000000000000000001000000 0x30420190c325860a4c908864224000 57 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_24_99_2 = true := by rfl
def t_p8_24_99_3 : CertTree := (B 0x9c7b6a5a55524f4e49 39 D (P 0x937657))
theorem ct_p8_24_99_3 : checkOneKTree (8) (131) 24 99 0x8009001040208048001000000 0x8000000000000000001000000 0x30420190c325860a4c908864224000 66 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_99_3 = true := by rfl
def t_p8_24_99_4 : CertTree := (B 0x524f49433a3934 42 (B 0x63a9857866616057544b4845423f3d36 66 (B 0 57 (B 0 51 (P 0x55) (B 0 72 (P 0x46) (K 0))) (P 0x4c)) (P 0x5e)) (B 0x3d 66 (B 0x665e5857 57 (B 0xb89f756d64514c48 51 D (P 0x5d)) (P 0x646348bbb88e7b5a5145)) (B 0xa3a266 57 (P 0x756d6948bbb88e7b6f5e5a45) (B 0x6db8a99c766f4c45 51 (P 0x55483f) (B 0 72 (P 0x463f) (X 0x5b3f (LeafCert.neither [14,50,35] [(21,[(-49,-1)])] [14,50,35] [[(14,1),(29,-1),(59,1),(72,1),(87,-1),(117,1)],[(21,1),(50,1),(51,-1),(66,1),(80,-1),(81,1),(95,1),(110,1)],[(21,1),(35,1),(81,1),(95,1),(96,1),(110,1)]] 0x4001800200000000000800200000 1 [])))))))
theorem ct_p8_24_99_4 : checkOneKTree (8) (131) 24 99 0x8009001040208048001000000 0x8000000000000000001000000 0x30420190c325860a4c908864224000 84 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_99_4 = true := by rfl
def t_p8_24_99_5 : CertTree := (B 0xb15552433d3c393734 42 (P 0x946f6961605d57514b36) (B 0x4f 51 (B 0x6c64514b 72 D (B 0x7c 66 D (P 0x8d8b7b73))) (B 0x64 66 (B 0x73 57 (P 0xa96f665e5d5a45) (P 0x5451b57b6a5a)) (P 0x635e5baea26657b27873))))
theorem ct_p8_24_99_5 : checkOneKTree (8) (131) 24 99 0x8009001040208048001000000 0x8000000000000000001000000 0x30420190c325860a4c908864224000 87 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_99_5 = true := by rfl
def hp1Cert_p8_24_99 : List CertTree := [t_p8_24_99_0,t_p8_24_99_1,t_p8_24_99_2,t_p8_24_99_3,t_p8_24_99_4,t_p8_24_99_5]

theorem checkHp1_p8_24_99 : checkKAll (8) (131) 24 99 (Nat.land 0x48009001040208048001200200 (rangeMask 24 99)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_99 = true := by
  have hPc : (Nat.land 0x48009001040208048001200200 (rangeMask 24 99)) = 0x8009001040208048001000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) = 0x8000000000000000001000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (8))))) = 0x30420190c325860a4c908864224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p8_24_99
  refine checkKAll_of_dirs (cs1 := [t_p8_24_99_3,t_p8_24_99_4,t_p8_24_99_5]) (aBits := [39,42,51,57]) (bBits := [66,72,84,87]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p8_24_99_0 ?_; refine checkKDirList_cons_tree ct_p8_24_99_1 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p8_24_99_2 ?_; rfl
  · refine checkKDirList_cons_tree ct_p8_24_99_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p8_24_99_4 ?_; refine checkKDirList_cons_tree ct_p8_24_99_5 ?_; rfl

def t_p8_24_102_0 : CertTree := (B 0x6f5855524f4c4948464543 72 (P 0x5b4e) (B 0x604e 51 (P 0x4b) (P 0x7c6a67)))
theorem ct_p8_24_102_0 : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 39 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_24_102_0 = true := by rfl
private abbrev v_p8_24_102_1 := verifyTree (8) (134) 24 102 18 false (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) 
def t_p8_24_102_1ll : CertTree := (B 0x51 72 D (B 0 51 (B 0x573f 66 (K 0) (P 0x48)) (B 0x573f 66 (P 0x48) (K 0))))
theorem ct_p8_24_102_1ll : v_p8_24_102_1 24 0x40008000000200048001000000 0x40008001040208048001000000 0x200200000321000a40100820020000 0x200200000121000a40000820020000 [(0x200000000101000040000800020000,0),(0x20000200000000000000,0x800000000000000),(0x200000000000000000020000000,0)] t_p8_24_102_1ll = true := by rfl
def t_p8_24_102_1lr : CertTree := (P 0x45)
theorem ct_p8_24_102_1lr : v_p8_24_102_1 24 0x40008000000000048001000000 0x40008001040008048001000000 0x200200000321000a40100820020000 0x200200000121000a40000820020000 [(0x200000000101000040000800020000,0),(0x20000200000000000000,0x800000000000000),(0x200000000000000000020000000,0)] t_p8_24_102_1lr = true := by rfl
def t_p8_24_102_1l : CertTree := (B 0x755e5b58554c49 57 t_p8_24_102_1ll t_p8_24_102_1lr)
theorem ct_p8_24_102_1l : v_p8_24_102_1 25 0x40000000000000048001000000 0x40008001040208048001000000 0x200200808321060a40908820020000 0x200200800000000000008820020000 [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_p8_24_102_1l = true :=
  verifyTree_B (Pr1 := 0x40008000000000048001000000) (Pc1 := 0x40008001040208048001000000) (rem1 := 0x200200000321060a40100820020000) (m1 := 0x200200000000000000000820020000) (c1 := [(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200200000321000a40100820020000) (m2 := 0x200200000121000a40000820020000) (c2 := [(0x200000000101000040000800020000,0),(0x20000200000000000000,0x800000000000000),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_1ll ct_p8_24_102_1lr
def t_p8_24_102_1rll : CertTree := (P 0x4b)
theorem ct_p8_24_102_1rll : v_p8_24_102_1 23 0x40000000000208040001000000 0x40000001040208040001000000 0x200808021000000008020000000 0x200808021000000008020000000 [(0x200000020000000000020000000,0x808001000000008000000000)] t_p8_24_102_1rll = true := by rfl
def t_p8_24_102_1rlr : CertTree := (P 0x5d)
theorem ct_p8_24_102_1rlr : v_p8_24_102_1 23 0x40000000000200040001000000 0x40000001040200040001000000 0x200808021000000008020000000 0x200808021000000008020000000 [(0x200000020000000000020000000,0x808001000000008000000000)] t_p8_24_102_1rlr = true := by rfl
def t_p8_24_102_1rl : CertTree := (B 0x9f75706f57514c4845 51 t_p8_24_102_1rll t_p8_24_102_1rlr)
theorem ct_p8_24_102_1rl : v_p8_24_102_1 24 0x40000000000200040001000000 0x40000001040208040001000000 0x200200808321060a40908820020000 0x200200800100000040008820020000 [(0x100000040000000000000,0),(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_p8_24_102_1rl = true :=
  verifyTree_B (Pr1 := 0x40000000000200040001000000) (Pc1 := 0x40000001040208040001000000) (rem1 := 0x200200808321040840908820020000) (m1 := 0x200200800100000040008820020000) (c1 := [(0x100000040000000000000,0),(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200808021000000008020000000) (m2 := 0x200808021000000008020000000) (c2 := [(0x200000020000000000020000000,0x808001000000008000000000)]) rfl rfl rfl ct_p8_24_102_1rll ct_p8_24_102_1rlr
def t_p8_24_102_1rrll : CertTree := D
theorem ct_p8_24_102_1rrll : v_p8_24_102_1 22 0x40000000040008040001000000 0x40000001040008040001000000 0x200000808200020a00108800020000 0x200000800200000a00008800020000 [(0x200000800200000a00008800020000,0)] t_p8_24_102_1rrll = true := by rfl
def t_p8_24_102_1rrlr : CertTree := (B 0x3f 72 (K 0x5442) (K 0x5442))
theorem ct_p8_24_102_1rrlr : v_p8_24_102_1 22 0x40000000040000040001000000 0x40000001040000040001000000 0x200000808200020a00108800020000 0x200000800200000a00008800020000 [(0x200000800200000a00008800020000,0)] t_p8_24_102_1rrlr = true := by rfl
def t_p8_24_102_1rrl : CertTree := (B 0x9a767066645a48 51 t_p8_24_102_1rrll t_p8_24_102_1rrlr)
theorem ct_p8_24_102_1rrl : v_p8_24_102_1 23 0x40000000040000040001000000 0x40000001040008040001000000 0x200200808220060a00908820020000 0x200200800000000000008820020000 [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_p8_24_102_1rrl = true :=
  verifyTree_B (Pr1 := 0x40000000040000040001000000) (Pc1 := 0x40000001040008040001000000) (rem1 := 0x200200808220020a00908820020000) (m1 := 0x200200800000000000008820020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200000808200020a00108800020000) (m2 := 0x200000800200000a00008800020000) (c2 := [(0x200000800200000a00008800020000,0)]) rfl rfl rfl ct_p8_24_102_1rrll ct_p8_24_102_1rrlr
def t_p8_24_102_1rrrl : CertTree := (B 0x553f 72 (K 0x5442) (K 0x5442))
theorem ct_p8_24_102_1rrrl : v_p8_24_102_1 22 0x40000000000008040001000000 0x40000001000008040001000000 0x200000808000060200108800020000 0x200000800000000200008800020000 [(0x200000800000000200008800020000,0)] t_p8_24_102_1rrrl = true := by rfl
def t_p8_24_102_1rrrr : CertTree := (B 0x553f 72 (K 0x5442) (K 0x5442))
theorem ct_p8_24_102_1rrrr : v_p8_24_102_1 22 0x40000000000000040001000000 0x40000001000000040001000000 0x200000808000060200108800020000 0x200000800000000200008800020000 [(0x200000800000000200008800020000,0)] t_p8_24_102_1rrrr = true := by rfl
def t_p8_24_102_1rrr : CertTree := (B 0x9a8e7c76705e48 51 t_p8_24_102_1rrrl t_p8_24_102_1rrrr)
theorem ct_p8_24_102_1rrr : v_p8_24_102_1 23 0x40000000000000040001000000 0x40000001000008040001000000 0x200200808220060a00908820020000 0x200200800000000000008820020000 [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_p8_24_102_1rrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000001000008040001000000) (rem1 := 0x200200808220060a00908820020000) (m1 := 0x200200800000000000008820020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200000808000060200108800020000) (m2 := 0x200000800000000200008800020000) (c2 := [(0x200000800000000200008800020000,0)]) rfl rfl rfl ct_p8_24_102_1rrrl ct_p8_24_102_1rrrr
def t_p8_24_102_1rr : CertTree := (B 0x5b51 66 t_p8_24_102_1rrl t_p8_24_102_1rrr)
theorem ct_p8_24_102_1rr : v_p8_24_102_1 24 0x40000000000000040001000000 0x40000001040008040001000000 0x200200808321060a40908820020000 0x200200800100000040008820020000 [(0x100000040000000000000,0),(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_p8_24_102_1rr = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000001040008040001000000) (rem1 := 0x200200808321060a40908820020000) (m1 := 0x200200800100000040008820020000) (c1 := [(0x100000040000000000000,0),(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200200808220060a00908820020000) (m2 := 0x200200800000000000008820020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_1rrl ct_p8_24_102_1rrr
def t_p8_24_102_1r : CertTree := (B 0x49 57 t_p8_24_102_1rl t_p8_24_102_1rr)
theorem ct_p8_24_102_1r : v_p8_24_102_1 25 0x40000000000000040001000000 0x40008001040208040001000000 0x200200808321060a40908820020000 0x200200800000000000008820020000 [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_p8_24_102_1r = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000001040208040001000000) (rem1 := 0x200200808321060a40908820020000) (m1 := 0x200200800000000000008820020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200200808321060a40908820020000) (m2 := 0x200200800100000040008820020000) (c2 := [(0x100000040000000000000,0),(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_1rl ct_p8_24_102_1rr
def t_p8_24_102_1 : CertTree := (B 0x524f46433d3a39 39 t_p8_24_102_1l t_p8_24_102_1r)
theorem ct_p8_24_102_1 : v_p8_24_102_1 26 0x40000000000000040001000000 0x40008001040208048001000000 0x20020190c325860a48908820020000 0x200200000000000000000820020000 [(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)] t_p8_24_102_1 = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40008001040208048001000000) (rem1 := 0x20020190c325860a48908820020000) (m1 := 0x200200000000000000000820020000) (c1 := [(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200200808321060a40908820020000) (m2 := 0x200200800000000000008820020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_1l ct_p8_24_102_1r
theorem ct_p8_24_102_1_k : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 42 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_24_102_1 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000000040001000000) (Pc2 := 0x40008001040208048001000000) (r2 := 0x300a0190c325860a48908864220000) (m2 := 0) (c2 := []) (r3 := 0x20020190c325860a48908820020000) (m3 := 0x200200000000000000000820020000) (c3 := [(0x200000000000000000000800020000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_1
private abbrev v_p8_24_102_2 := verifyTree (8) (134) 24 102 27 false (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) 
def t_p8_24_102_2l : CertTree := (P 0xa396695a4c)
theorem ct_p8_24_102_2l : v_p8_24_102_2 25 0x40000000000008040001000000 0x40009001040208048001000000 0x200000808321060244908000020000 0x200000800000040000108000020000 [(0x800000040000008000000000,0),(0x200000000000000000100000020000,0)] t_p8_24_102_2l = true := by rfl
def t_p8_24_102_2rl : CertTree := (B 0x7b645b585749 57 (P 0x5145) (B 0x45 66 (B 0 72 D (K 0)) (P 0x48)))
theorem ct_p8_24_102_2rl : v_p8_24_102_2 24 0x40000000000008008001000000 0x40008001040208008001000000 0x200000808321060244108000020000 0x200000800020040200108000020000 [(0x20000200000000000000,0),(0x800000040000008000000000,0),(0x200000000000000000100000020000,0)] t_p8_24_102_2rl = true := by rfl
def t_p8_24_102_2rr : CertTree := (B 0x5749 66 D (B 0x7b6448 57 (B 0x5145 72 D (K 0x42)) (B 0x5145 72 (K 0x5442) (K 0x5442))))
theorem ct_p8_24_102_2rr : v_p8_24_102_2 24 0x40000000000008000001000000 0x40008001040208000001000000 0x200000808321060244108000020000 0x200000800020040200108000020000 [(0x20000200000000000000,0),(0x800000040000008000000000,0),(0x200000000000000000100000020000,0)] t_p8_24_102_2rr = true := by rfl
def t_p8_24_102_2r : CertTree := (B 0x754c 39 t_p8_24_102_2rl t_p8_24_102_2rr)
theorem ct_p8_24_102_2r : v_p8_24_102_2 25 0x40000000000008000001000000 0x40009001040208008001000000 0x200000808321060244908000020000 0x200000800000040000108000020000 [(0x800000040000008000000000,0),(0x200000000000000000100000020000,0)] t_p8_24_102_2r = true :=
  verifyTree_B (Pr1 := 0x40000000000008000001000000) (Pc1 := 0x40008001040208008001000000) (rem1 := 0x200000808321060244908000020000) (m1 := 0x200000800000040000108000020000) (c1 := [(0x800000040000008000000000,0),(0x200000000000000000100000020000,0)]) (r2 := 0x200000808321060244108000020000) (m2 := 0x200000800020040200108000020000) (c2 := [(0x20000200000000000000,0),(0x800000040000008000000000,0),(0x200000000000000000100000020000,0)]) rfl rfl rfl ct_p8_24_102_2rl ct_p8_24_102_2rr
def t_p8_24_102_2 : CertTree := (B 0x55524f4b43 42 t_p8_24_102_2l t_p8_24_102_2r)
theorem ct_p8_24_102_2 : v_p8_24_102_2 26 0x40000000000008000001000000 0x40009001040208048001000000 0x20020080c325860244908020020000 0x200200800000000000108020020000 [(0x200000000000000000100000020000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)] t_p8_24_102_2 = true :=
  verifyTree_B (Pr1 := 0x40000000000008000001000000) (Pc1 := 0x40009001040208048001000000) (rem1 := 0x20020080c325860244908020020000) (m1 := 0x200200800000000000108020020000) (c1 := [(0x200000000000000000100000020000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200000808321060244908000020000) (m2 := 0x200000800000040000108000020000) (c2 := [(0x800000040000008000000000,0),(0x200000000000000000100000020000,0)]) rfl rfl rfl ct_p8_24_102_2l ct_p8_24_102_2r
theorem ct_p8_24_102_2_k : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 51 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_24_102_2 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000008000001000000) (Pc2 := 0x40009001040208048001000000) (r2 := 0x300a0190c325860244908864220000) (m2 := 0) (c2 := []) (r3 := 0x20020080c325860244908020020000) (m3 := 0x200200800000000000108020020000) (c3 := [(0x200000000000000000100000020000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_2
private abbrev v_p8_24_102_3 := verifyTree (8) (134) 24 102 33 false (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) 
def t_p8_24_102_3l : CertTree := (P 0x5d)
theorem ct_p8_24_102_3l : v_p8_24_102_3 25 0x40000000000200008001000000 0x40009000040200048001000000 0x200200808321000844808020020000 0x200200808000000004808020020000 [(0x200000800000000004008000020000,0),(0x8000000000800000000000,0),(0x200000000000000000020000000,0)] t_p8_24_102_3l = true := by rfl
def t_p8_24_102_3r : CertTree := (B 0x9f6f6a5d49 42 D (B 0x4c 66 (K 0x4e48) (K 0x4e48)))
theorem ct_p8_24_102_3r : v_p8_24_102_3 25 0x40000000000200000001000000 0x40009000040200040001000000 0x200200808321000844808020020000 0x200200808000000004808020020000 [(0x200000800000000004008000020000,0),(0x8000000000800000000000,0),(0x200000000000000000020000000,0)] t_p8_24_102_3r = true := by rfl
def t_p8_24_102_3 : CertTree := (B 0x6755524f46 39 t_p8_24_102_3l t_p8_24_102_3r)
theorem ct_p8_24_102_3 : v_p8_24_102_3 26 0x40000000000200000001000000 0x40009000040200048001000000 0x20020080832584084c808020020000 0x200200808000000004808020020000 [(0x200000000000000004000000020000,0),(0x8000000000800000000000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)] t_p8_24_102_3 = true :=
  verifyTree_B (Pr1 := 0x40000000000200000001000000) (Pc1 := 0x40009000040200048001000000) (rem1 := 0x20020080832584084c808020020000) (m1 := 0x200200808000000004808020020000) (c1 := [(0x200000000000000004000000020000,0),(0x8000000000800000000000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200200808321000844808020020000) (m2 := 0x200200808000000004808020020000) (c2 := [(0x200000800000000004008000020000,0),(0x8000000000800000000000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_3l ct_p8_24_102_3r
theorem ct_p8_24_102_3_k : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 57 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) false t_p8_24_102_3 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000200000001000000) (Pc2 := 0x40009000040200048001000000) (r2 := 0x300a0190c32584084c908864220000) (m2 := 0) (c2 := []) (r3 := 0x20020080832584084c808020020000) (m3 := 0x200200808000000004808020020000) (c3 := [(0x200000000000000004000000020000,0),(0x8000000000800000000000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_3
private abbrev v_p8_24_102_4 := verifyTree (8) (134) 24 102 36 true (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) 
def t_p8_24_102_4l : CertTree := D
theorem ct_p8_24_102_4l : v_p8_24_102_4 25 0x40000000040000008001000000 0x40009000040000048001000000 0x200000800320000a40008000020000 0x200000800200000800008000020000 [(0x200000800200000800008000020000,0)] t_p8_24_102_4l = true := by rfl
def t_p8_24_102_4r : CertTree := (B 0x6d49 42 (P 0x5a4c) (K 0x704c))
theorem ct_p8_24_102_4r : v_p8_24_102_4 25 0x40000000040000000001000000 0x40009000040000040001000000 0x200000800320000a40008000020000 0x200000800200000800008000020000 [(0x200000800200000800008000020000,0)] t_p8_24_102_4r = true := by rfl
def t_p8_24_102_4 : CertTree := (B 0xa6947b7864524e 39 t_p8_24_102_4l t_p8_24_102_4r)
theorem ct_p8_24_102_4 : v_p8_24_102_4 26 0x40000000040000000001000000 0x40009000040000048001000000 0x200200808321820a40808020020000 0x200200808200000000808020020000 [(0x200000000200000000000000020000,0),(0x8000000000800000000000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)] t_p8_24_102_4 = true :=
  verifyTree_B (Pr1 := 0x40000000040000000001000000) (Pc1 := 0x40009000040000048001000000) (rem1 := 0x200200808321820a40808020020000) (m1 := 0x200200808200000000808020020000) (c1 := [(0x200000000200000000000000020000,0),(0x8000000000800000000000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)]) (r2 := 0x200000800320000a40008000020000) (m2 := 0x200000800200000800008000020000) (c2 := [(0x200000800200000800008000020000,0)]) rfl rfl rfl ct_p8_24_102_4l ct_p8_24_102_4r
theorem ct_p8_24_102_4_k : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 66 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_102_4 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000040000000001000000) (Pc2 := 0x40009000040000048001000000) (r2 := 0x300a0190c321820a4c908864220000) (m2 := 0) (c2 := []) (r3 := 0x200200808321820a40808020020000) (m3 := 0x200200808200000000808020020000) (c3 := [(0x200000000200000000000000020000,0),(0x8000000000800000000000,0),(0x800000000000008000000000,0),(0x200000000000000000020000000,0)]) rfl rfl rfl ct_p8_24_102_4
private abbrev v_p8_24_102_5 := verifyTree (8) (134) 24 102 30 true (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) 
def t_p8_24_102_5l : CertTree := (P 0x6d6a58)
theorem ct_p8_24_102_5l : v_p8_24_102_5 25 0x40000001000000008001000000 0x40009001040200048001000000 0x200200808220020a44808020020000 0x200200800000000000008020020000 [(0x800000000000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5l = true := by rfl
def t_p8_24_102_5rl : CertTree := (P 0x5d514c45)
theorem ct_p8_24_102_5rl : v_p8_24_102_5 24 0x40000001000200000001000000 0x40001001040200040001000000 0x200200808220020a04808020020000 0x200200800000020000008020020000 [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5rl = true := by rfl
def t_p8_24_102_5rrll : CertTree := (P 0x6c6a66645e5a48)
theorem ct_p8_24_102_5rrll : v_p8_24_102_5 22 0x40001001040000040001000000 0x40001001040000040001000000 0x200200808220020a00808020020000 0x200200800020020200008020020000 [(0x20000200000000000000,0),(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5rrll = true :=
  verifyTree_P (Pr1 := 0x40001001040000040001000000) (Pc1 := 0x40001001040000040001000000) (rem1 := 0x200200808220020a00808020020000) (m1 := 0x200200800020020200008020020000) (c1 := [(0x20000200000000000000,0),(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p8_24_102_5rrlr : CertTree := (P 0x726a66605e4e48)
theorem ct_p8_24_102_5rrlr : v_p8_24_102_5 22 0x40001001000000040001000000 0x40001001000000040001000000 0x200200808220020a00808020020000 0x200200800020020200008020020000 [(0x20000200000000000000,0),(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5rrlr = true :=
  verifyTree_P (Pr1 := 0x40001001000000040001000000) (Pc1 := 0x40001001000000040001000000) (rem1 := 0x200200808220020a00808020020000) (m1 := 0x200200800020020200008020020000) (c1 := [(0x20000200000000000000,0),(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p8_24_102_5rrl : CertTree := (B 0x4c 66 t_p8_24_102_5rrll t_p8_24_102_5rrlr)
theorem ct_p8_24_102_5rrl : v_p8_24_102_5 23 0x40000001000000040001000000 0x40001001040000040001000000 0x200200808220020a00808020020000 0x200200800000020000008020020000 [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5rrl = true :=
  verifyTree_B (Pr1 := 0x40001001000000040001000000) (Pc1 := 0x40001001040000040001000000) (rem1 := 0x200200808220020a00808020020000) (m1 := 0x200200800000020000008020020000) (c1 := [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) (r2 := 0x200200808220020a00808020020000) (m2 := 0x200200800020020200008020020000) (c2 := [(0x20000200000000000000,0),(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) rfl rfl rfl ct_p8_24_102_5rrll ct_p8_24_102_5rrlr
def t_p8_24_102_5rrr : CertTree := (B 0x7c604c 66 (K 0x645e5a48) (K 0x5e544e48))
theorem ct_p8_24_102_5rrr : v_p8_24_102_5 23 0x40000001000000000001000000 0x40001001040000000001000000 0x200200808220020a00808020020000 0x200200800000020000008020020000 [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5rrr = true := by rfl
def t_p8_24_102_5rr : CertTree := (B 0x45 42 t_p8_24_102_5rrl t_p8_24_102_5rrr)
theorem ct_p8_24_102_5rr : v_p8_24_102_5 24 0x40000001000000000001000000 0x40001001040000040001000000 0x200200808220020a04808020020000 0x200200800000020000008020020000 [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5rr = true :=
  verifyTree_B (Pr1 := 0x40000001000000000001000000) (Pc1 := 0x40001001040000040001000000) (rem1 := 0x200200808220020a04808020020000) (m1 := 0x200200800000020000008020020000) (c1 := [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) (r2 := 0x200200808220020a00808020020000) (m2 := 0x200200800000020000008020020000) (c2 := [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) rfl rfl rfl ct_p8_24_102_5rrl ct_p8_24_102_5rrr
def t_p8_24_102_5r : CertTree := (B 0x5849 57 t_p8_24_102_5rl t_p8_24_102_5rr)
theorem ct_p8_24_102_5r : v_p8_24_102_5 25 0x40000001000000000001000000 0x40009001040200040001000000 0x200200808220020a44808020020000 0x200200800000000000008020020000 [(0x800000000000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5r = true :=
  verifyTree_B (Pr1 := 0x40000001000000000001000000) (Pc1 := 0x40001001040200040001000000) (rem1 := 0x200200808220020a44808020020000) (m1 := 0x200200800000000000008020020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) (r2 := 0x200200808220020a04808020020000) (m2 := 0x200200800000020000008020020000) (c2 := [(0x800000020000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) rfl rfl rfl ct_p8_24_102_5rl ct_p8_24_102_5rr
def t_p8_24_102_5 : CertTree := (B 0x55524f4643 39 t_p8_24_102_5l t_p8_24_102_5r)
theorem ct_p8_24_102_5 : v_p8_24_102_5 26 0x40000001000000000001000000 0x40009001040200048001000000 0x20020080c224860a4c808020020000 0x200200800000000000008020020000 [(0x800000000000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)] t_p8_24_102_5 = true :=
  verifyTree_B (Pr1 := 0x40000001000000000001000000) (Pc1 := 0x40009001040200048001000000) (rem1 := 0x20020080c224860a4c808020020000) (m1 := 0x200200800000000000008020020000) (c1 := [(0x800000000000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) (r2 := 0x200200808220020a44808020020000) (m2 := 0x200200800000000000008020020000) (c2 := [(0x800000000000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) rfl rfl rfl ct_p8_24_102_5l ct_p8_24_102_5r
theorem ct_p8_24_102_5_k : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 72 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_102_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000001000000000001000000) (Pc2 := 0x40009001040200048001000000) (r2 := 0x300a0190c224860a4c908864220000) (m2 := 0) (c2 := []) (r3 := 0x20020080c224860a4c808020020000) (m3 := 0x200200800000000000008020020000) (c3 := [(0x800000000000008000000000,0),(0x200000000000000000020000000,0),(0x200000000000000000000000020000,0)]) rfl rfl rfl ct_p8_24_102_5
def t_p8_24_102_6 : CertTree := (B 0x524f46433a39 39 (B 0x755e5b58554c49 66 (P 0x73705a48) (P 0x7348)) (B 0x49 57 (B 0x9f756f4c45 51 (P 0xa360554b3f) (P 0x67605d57553f)) (B 0x5b5145 66 (P 0x6c6aae9c967b7870665a48) (B 0xaea576665e48 72 (B 0xa672644e 51 D (X 0 LeafCert.inExtraK0)) (P 0x6a60544e)))))
theorem ct_p8_24_102_6 : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 84 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_102_6 = true := by rfl
def t_p8_24_102_7 : CertTree := (B 0x5855524f4c4948464543 57 (P 0x6d6a5e5b) (B 0x6f 72 (P 0x5b4e) (P 0x5d4e)))
theorem ct_p8_24_102_7 : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 87 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_102_7 = true := by rfl
def t_p8_24_102_8 : CertTree := (B 0x524e48464543423f 39 (P 0x605d5554514f) (B 0 87 (P 0x5b585554514f) (B 0x5149 42 (P 0x6f6663605d5754) (B 0x4f 84 (P 0x5d5b585554) (B 0x5754 51 (P 0x75645d55) (P 0x9796755d))))))
theorem ct_p8_24_102_8 : checkOneKTree (8) (134) 24 102 0x48009001040208048001000000 0x40000000000000000001000000 0x300a0190c325860a4c908864220000 99 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) true t_p8_24_102_8 = true := by rfl
def hp1Cert_p8_24_102 : List CertTree := [t_p8_24_102_0,t_p8_24_102_1,t_p8_24_102_2,t_p8_24_102_3,t_p8_24_102_4,t_p8_24_102_5,t_p8_24_102_6,t_p8_24_102_7,t_p8_24_102_8]

theorem checkHp1_p8_24_102 : checkKAll (8) (134) 24 102 (Nat.land 0x48009001040208048001200200 (rangeMask 24 102)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_24_102 = true := by
  have hPc : (Nat.land 0x48009001040208048001200200 (rangeMask 24 102)) = 0x48009001040208048001000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) = 0x40000000000000000001000000 := by rfl
  have hRem : (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (8))))) = 0x300a0190c325860a4c908864220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p8_24_102
  refine checkKAll_of_dirs (cs1 := [t_p8_24_102_4,t_p8_24_102_5,t_p8_24_102_6,t_p8_24_102_7,t_p8_24_102_8]) (aBits := [39,42,51,57]) (bBits := [66,72,84,87,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p8_24_102_0 ?_; refine checkKDirList_cons_tree ct_p8_24_102_1_k ?_; refine checkKDirList_cons_tree ct_p8_24_102_2_k ?_; refine checkKDirList_cons_tree ct_p8_24_102_3_k ?_; rfl
  · refine checkKDirList_cons_tree ct_p8_24_102_4_k ?_; refine checkKDirList_cons_tree ct_p8_24_102_5_k ?_; refine checkKDirList_cons_tree ct_p8_24_102_6 ?_; refine checkKDirList_cons_tree ct_p8_24_102_7 ?_; refine checkKDirList_cons_tree ct_p8_24_102_8 ?_; rfl

def hp0Cert_p8_24 : List (List CertTree) := [hp1Cert_p8_24_39,hp1Cert_p8_24_42,hp1Cert_p8_24_51,hp1Cert_p8_24_57,hp1Cert_p8_24_66,hp1Cert_p8_24_72,hp1Cert_p8_24_84,hp1Cert_p8_24_87,hp1Cert_p8_24_99,hp1Cert_p8_24_102]

theorem checkHp0_p8_24 : checkHp0Cert (8) 0x48009001040208048001200200 24 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [39,42,51,57,66,72,84,87,99,102] hp0Cert_p8_24 = true := by
  unfold hp0Cert_p8_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_24_102 ?_
  rfl

def hp1Cert_p8_39_42 : List CertTree :=
[]

theorem checkHp1_p8_39_42 : checkKAll (8) (89) 39 42 (Nat.land 0x48009001040208048001200200 (rangeMask 39 42)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_42 = true := by rfl

def hp1Cert_p8_39_51 : List CertTree :=
[(X 0x7c7b756a676664615e5b5a58524c (LeafCert.neither [35,32] [(87,[(-40,-1),(-37,-1),(-34,2),(-28,1),(-22,-2),(-16,-2),(-13,2)]),(72,[(-28,1),(-25,-1),(-22,1),(-16,2),(-13,-1)]),(29,[(-28,1),(-25,-1),(-22,1),(-16,1)]),(26,[(-28,-1),(-25,1),(-22,-1)]),(17,[(-37,-1),(-34,1),(-28,1)]),(14,[(-25,1)]),(2,[(-37,1)]),(11,[(-40,1)])] [32,87] [[(32,1),(35,1),(44,1),(54,1),(57,1),(66,1)],[(2,1),(5,1),(11,1),(14,1),(26,-1),(29,1),(35,1),(44,1),(54,1),(57,1),(81,1),(87,2),(96,1)]] 0x40240100900000000 1 [(-40,-3),(-37,-5),(-34,11),(-28,7),(-25,-1),(-22,-9),(-13,9)]))]

theorem checkHp1_p8_39_51 : checkKAll (8) (98) 39 51 (Nat.land 0x48009001040208048001200200 (rangeMask 39 51)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 51)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_51 = true := by rfl

def hp1Cert_p8_39_57 : List CertTree :=
[(P 0x767573706f63)]

theorem checkHp1_p8_39_57 : checkKAll (8) (104) 39 57 (Nat.land 0x48009001040208048001200200 (rangeMask 39 57)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 57)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_57 = true := by rfl

def hp1Cert_p8_39_66 : List CertTree :=
[(B 0x75706d6a67615b585755 51 (P 0x6966) (B 0x8e7c 57 D (K 0x60)))]

theorem checkHp1_p8_39_66 : checkKAll (8) (113) 39 66 (Nat.land 0x48009001040208048001200200 (rangeMask 39 66)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_66 = true := by rfl

def hp1Cert_p8_39_72 : List CertTree :=
[(B 0x756a6764615e5b524f4c49463d3a 66 (B 0x6d574539 51 D (B 0x5d 57 D (K 0))) (B 0x6d3c 51 (B 0xbb9d8b7b7372664b48 57 (P 0x6c6360) (K 0x575142)) (B 0x9d8e7b72665a574b483f 57 D (K 0))))]

theorem checkHp1_p8_39_72 : checkKAll (8) (119) 39 72 (Nat.land 0x48009001040208048001200200 (rangeMask 39 72)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_72 = true := by rfl

def hp1Cert_p8_39_84 : List CertTree :=
[(B 0x6158524943403d3a 66 (B 0x705e 51 (P 0x97918e887c7b76756f6d67665b) (B 0x6657 57 (P 0x97918e88857c7b766f6d5b45) (P 0xac9f978b7b767345))) (B 0x9f767548 51 (P 0x8e887c7b6f6d6a67645e57) (B 0x66 72 (B 0xa6887c7b6f6d69645e4b 57 (X 0x51 LeafCert.inExtraK0) (P 0x45)) (P 0x6f9d9c8e7b70696463544b423f)))),(B 0x94937c736a615e5d5b5854524b4948464342 66 (P 0x51) (P 0x6d605751)),(P 0x7c7b766a66615e5b5a5857524e4c4948),(P 0x7c7b766a66615e5b5a5857524e4c4948),(P 0x8e887c7876736d6a6766615e5d5b5854524b4948464342)]

theorem checkHp1_p8_39_84 : checkKAll (8) (131) 39 84 (Nat.land 0x48009001040208048001200200 (rangeMask 39 84)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 84)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_84 = true := by rfl

def hp1Cert_p8_39_87 : List CertTree :=
[(P 0x946f9f9675615e5855524c4845),(B 0x58524c40 42 (B 0x7564615e5b4b 57 (P 0x8e7c766a66) (B 0x8e6f45 66 (P 0x48) (P 0x665a574e))) D),(B 0x786a665d5855524c 42 (P 0x72706c61605e5b57) D),(P 0x7872706f6d6a6967615d585554524e4c),(B 0x5b5855524c 42 (P 0x7b736f6d6a6664615e4b) D),(P 0x6c6a9f96938d7c76756f615e5855524845)]

theorem checkHp1_p8_39_87 : checkKAll (8) (134) 39 87 (Nat.land 0x48009001040208048001200200 (rangeMask 39 87)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_87 = true := by rfl

def hp1Cert_p8_39_99 : List CertTree :=
[(B 0x61524f49483a3937 66 (B 0x705a 51 (P 0x675e5b58574c4b) (B 0 72 (B 0xae756a54 87 (P 0x635b4e3f) (B 0x63573f 57 D (P 0x725b))) (P 0x75aea39493786454))) (B 0x5a57 72 (B 0xae7554 87 D (P 0x64635d514e)) (B 0x54 57 (B 0x7873704c 87 (P 0x5d5b58514e) (P 0x695d)) (B 0x69ae9d7870 51 (P 0x6f6c6766644b) (P 0x8e7c7b7566))))),(B 0x6a6463605d4b494840 84 D (P 0x665b)),(P 0x7b7870636160),(P 0x706d6c6a6966615e575251),(P 0x8b7c726d6c6a6966615e575251),(B 0xa97561605e524f4c494843 57 (P 0x635b5a45) (B 0x766f6d5b 51 (P 0x6658) (B 0 66 (P 0x6658) (B 0 72 (P 0x64) (X 0 LeafCert.inExtraK0))))),(B 0xa26461524f4c494840 57 (P 0x66636045) (P 0x7c7b6f6a5e))]

theorem checkHp1_p8_39_99 : checkKAll (8) (146) 39 99 (Nat.land 0x48009001040208048001200200 (rangeMask 39 99)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_99 = true := by rfl

def hp1Cert_p8_39_102 : List CertTree :=
[(B 0xae61524f49463d3736 87 (B 0x645e5b585542 66 (P 0x57) (P 0x726d67574e)) (B 0x75584b42 84 (P 0x48) (B 0x5e 57 D (B 0x5b 66 (B 0x574e 51 D (B 0x3f 72 (K 0x5451) (K 0x5451))) (B 0x5a574e 51 (B 0x553f 72 (K 0x5451) (K 0x5451)) (B 0x553f 72 (K 0x5451) (K 0x5451))))))),(B 0 42 (B 0x615a55524c4b4948 87 (P 0x726f675e9f6458) (P 0x6663605742)) (B 0xbb5a4b48 87 (P 0x63605d4240) (B 0 66 (P 0xaea28d7c706f6c605554514e) (B 0x58554c 57 (B 0x78b19c96706c6966 72 D (B 0x5d 84 (P 0x45) (K 0x5b))) (B 0x6c69 84 (P 0x64605e5b57494543) (B 0x9c7c6664635b5745 72 (K 0x5451) (K 0x5451))))))),(B 0x735855524946 42 (P 0x5e5d54) (B 0x5e4c48 72 (P 0x605d5b5754) (B 0x6a51 66 (K 0x726d64574e) (K 0x76726d574e)))),(B 0x61584e 57 (P 0x69645b5752) (B 0xa5977669645b 42 (P 0x7870675a) (B 0x7057 72 (K 0x5451) (K 0x5451)))),(B 0x785552 42 (P 0x729f9d907b676157) (B 0x7b6a675d5754 57 D (K 0x5b))),(B 0x73665855524946 66 (P 0x6964615a574e) (P 0x64619c6d6aae9f766c574e)),(B 0x695857555452 72 (P 0x6d6a5d5b) (P 0x5e9f7c6a5d)),(B 0x696663605d5a5754514e4845423f3936 66 (P 0xb1ae75706f) (B 0xab70 51 (P 0x6c55) (P 0x6f55)))]

theorem checkHp1_p8_39_102 : checkKAll (8) (149) 39 102 (Nat.land 0x48009001040208048001200200 (rangeMask 39 102)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_39_102 = true := by rfl

def hp0Cert_p8_39 : List (List CertTree) := [hp1Cert_p8_39_42,hp1Cert_p8_39_51,hp1Cert_p8_39_57,hp1Cert_p8_39_66,hp1Cert_p8_39_72,hp1Cert_p8_39_84,hp1Cert_p8_39_87,hp1Cert_p8_39_99,hp1Cert_p8_39_102]

theorem checkHp0_p8_39 : checkHp0Cert (8) 0x48009001040208048001200200 39 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [42,51,57,66,72,84,87,99,102] hp0Cert_p8_39 = true := by
  unfold hp0Cert_p8_39
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_39_102 ?_
  rfl

def hp1Cert_p8_42_51 : List CertTree :=
[]

theorem checkHp1_p8_42_51 : checkKAll (8) (101) 42 51 (Nat.land 0x48009001040208048001200200 (rangeMask 42 51)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_51 = true := by rfl

def hp1Cert_p8_42_57 : List CertTree :=
[(P 0x7875736f6c6a69676661605d575554)]

theorem checkHp1_p8_42_57 : checkKAll (8) (107) 42 57 (Nat.land 0x48009001040208048001200200 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_57 = true := by rfl

def hp1Cert_p8_42_66 : List CertTree :=
[(P 0x76757372706c6a696766605d5b5a57514f4c),(K 0x8d7876757372706c6a696766645d5b5a5754514f4c)]

theorem checkHp1_p8_42_66 : checkKAll (8) (116) 42 66 (Nat.land 0x48009001040208048001200200 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_66 = true := by rfl

def hp1Cert_p8_42_72 : List CertTree :=
[(B 0x9a7c7b756a6664615857554f4c464240 57 (P 0x6f6c675d4e) (X 0xa6887673675a4e (LeafCert.neither [35,44] [(5,[(-28,1)])] [35,44] [[(5,1),(14,1),(35,1),(87,1),(96,1),(117,1)],[(5,-1),(14,-1),(44,1),(57,1),(65,1),(66,1),(96,-1),(117,-1)]] 0x200001008000000000000800004020 1 [(-28,3)]))),(B 0xb87c7675706657554f4c4846403d 51 (B 0x8e7b786a60583f 57 (P 0x5a45) (P 0x5a45)) (B 0x9d9078726760584e3f 57 D (K 0)))]

theorem checkHp1_p8_42_72 : checkKAll (8) (122) 42 72 (Nat.land 0x48009001040208048001200200 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_72 = true := by rfl

def hp1Cert_p8_42_84 : List CertTree :=
[(B 0x61554c4340 57 (B 0x6f45 72 (P 0x91887c7b76756764605e5b58) (B 0x9f9378736a5d4b42 66 (P 0x5e5a54514e48) (P 0x6964635a5448))) (B 0x6c5da9755b5745 66 (P 0x6d6664635a54) (B 0x9c887b6d6664635a 72 D (K 0)))),(P 0x706f6a696761605d58554c4b),(K 0x72706d6c6a666463605b5a58554e4c4b),(B 0x756158554c4b43 57 (P 0x9a7c7b72706f6967645e5d5b45) (B 0x675145 66 (X 0x7670664e48 LeafCert.inExtraK0) (K 0x8e7c72706a66645e5a4e48)))]

theorem checkHp1_p8_42_84 : checkKAll (8) (134) 42 84 (Nat.land 0x48009001040208048001200200 (rangeMask 42 84)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 84)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_84 = true := by rfl

def hp1Cert_p8_42_87 : List CertTree :=
[(B 0xa2766fa99f887b756c6963615a544e4b494542 57 (P 0x645e) (B 0x5e 66 D (B 0 72 D (K 0)))),(B 0x967369a0756f6361605d5b51 66 (P 0x55) (P 0x7c55)),(P 0x75706f69635d5b5a5857),(B 0x73a596756f6963615e5d5b51 66 (P 0x57) (P 0x7c5a)),(P 0x9f75726f6c696663615d5a48)]

theorem checkHp1_p8_42_87 : checkKAll (8) (137) 42 87 (Nat.land 0x48009001040208048001200200 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_87 = true := by rfl

def hp1Cert_p8_42_99 : List CertTree :=
[(B 0x6657544b4645423f 72 (P 0x6c6a6361605d5552) (B 0x605d4f 87 (P 0x5b5a40) (B 0x58 57 (B 0x96938e7c757369 66 (B 0 84 (K 0) (P 0x43)) (P 0x55)) (B 0x9369 66 (B 0x5a 84 (P 0x5b514c43) (X 0x8d7c7b7675 LeafCert.inExtraK0)) (P 0x7c6d64635a55))))),(P 0x948875706f69614f4b49),(B 0x7570665a57544e 57 (P 0x7b76726c69) (P 0x726d6c64)),(P 0x6c6a6964615d5a5857555452),(B 0x7069614f4b49 72 (P 0x605e5d5b5851) (P 0x676663605d5b5a5451)),(B 0x614f4b49 66 (B 0x705a574e 57 (P 0x736f6c66635d) (B 0x6f69 72 (P 0x64635d) (B 0x7c735d 84 (P 0x5b4c45) (X 0x6c635e5b4c LeafCert.inExtraK0)))) (B 0x757069665d5a57554e 84 (P 0x6c6a635e) (P 0x7b6c)))]

theorem checkHp1_p8_42_99 : checkKAll (8) (149) 42 99 (Nat.land 0x48009001040208048001200200 (rangeMask 42 99)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 99)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_99 = true := by rfl

def hp1Cert_p8_42_102 : List CertTree :=
[(B 0x614f4c4b494240 84 (B 0x675d48 66 (P 0x8e877c7b76706655) (B 0x75a08e6d9c7b7666 57 D (B 0 87 D (P 0x5b)))) (B 0xa5756d675e 72 (B 0x7b5d54 66 D (B 0x5a 57 D (B 0 87 D (K 0)))) (B 0x5d54 57 (B 0x69645b 66 (B 0 87 (K 0) (P 0x45)) (P 0x5a)) (B 0x6c69 66 D (B 0x5a 87 D (K 0x5b)))))),(B 0x967c70665e554f 57 D (B 0x735b 72 (K 0x6c54) (K 0x6c54))),(B 0x75675e5d55 72 (P 0x6a6460) (P 0x8e7c766d6460)),(P 0x6f6c69666361605d5a5754)]

theorem checkHp1_p8_42_102 : checkKAll (8) (152) 42 102 (Nat.land 0x48009001040208048001200200 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (8))))) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) hp1Cert_p8_42_102 = true := by rfl

def hp0Cert_p8_42 : List (List CertTree) := [hp1Cert_p8_42_51,hp1Cert_p8_42_57,hp1Cert_p8_42_66,hp1Cert_p8_42_72,hp1Cert_p8_42_84,hp1Cert_p8_42_87,hp1Cert_p8_42_99,hp1Cert_p8_42_102]

theorem checkHp0_p8_42 : checkHp0Cert (8) 0x48009001040208048001200200 42 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [51,57,66,72,84,87,99,102] hp0Cert_p8_42 = true := by
  unfold hp0Cert_p8_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p8_42_102 ?_
  rfl

def hp0Cert_p8_51 : List (List CertTree) :=
[[(P 0x94756f6a67645e5b554c494846),(P 0x726d6c676664),(P 0x75736f6a6967605e5d5b57554c)],[(B 0x67645e5b584c4b49484643 66 (B 0x787675736d6a57 57 (P 0x5a) (P 0x45)) (P 0x8576666357))],[(B 0x6660 87 (P 0x6c6a696463) (B 0x976964 72 (P 0x67) (P 0x7873))),(B 0x8e7c7b7664635d5755544f 72 (P 0x52) (K 0x58)),(P 0x5b5755544f),(P 0x66)],[(B 0x705e5b5a58554f4b49 84 (P 0x6763605d51) (B 0x6d60 72 (P 0x6a645d) (B 0x6c5d 66 D (B 0x69 87 D (K 0x63))))),(P 0x6f6c64605d5a),(B 0x9d93907b6f69605e5a55 66 D (K 0x63)),(P 0x8e76756f6966605d),(P 0x6f6c64605d5a),(B 0x5857554c4b4948 57 (B 0x705e5b5a 66 (P 0x916d6a676664) (B 0x66 84 (P 0x6d6c6a6764) (P 0x6f91766c67))) (P 0x8d7566605e5d5b5a45))]]

theorem checkHp0_p8_51 : checkHp0Cert (8) 0x48009001040208048001200200 51 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [57,66,72,84,87,99,102] hp0Cert_p8_51 = true := by rfl

def hp0Cert_p8_57 : List (List CertTree) :=
[[(B 0x755a575554514e 72 (P 0x67524f) (P 0x7b76726c6a696764605e5b584f)),(P 0x7b73706f6d6c6a69676463605d5a58575452)],[(P 0x706f6d5755)],[(P 0x978d87847b6766645e5b),(P 0x6c69676463605e5d),(P 0x6c6967666463605e5d),(B 0x8b706a696664635e5d5a58 72 (P 0x6d) (P 0x7f7c))],[(B 0x675b5a514f 84 (P 0x76756d6c616057) (B 0x917c7b6d6058 72 D (B 0x6c 87 D (K 0x63)))),(B 0x69967363605e5d5b5a 84 (P 0x58) (K 0)),(B 0x917363605e5d5b5a 84 (P 0x58) (X 0 LeafCert.inExtraK0)),(P 0x757066605e4c)]]

theorem checkHp0_p8_57 : checkHp0Cert (8) 0x48009001040208048001200200 57 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [66,72,84,87,99,102] hp0Cert_p8_57 = true := by rfl

def hp0Cert_p8_66 : List (List CertTree) :=
[[(P 0x76706d6c66646360)],[(P 0x8d8887827c7b7675706f66635a5755)],[(B 0x75726d6c69635d5a57 84 (P 0x5e) (P 0x7667)),(P 0x61)],[(B 0x6d6a67645a58 84 (P 0x726c6660) (B 0x91766c60 87 D (K 0))),(P 0x6d61605d),(P 0x706f6c69676663605d5a5451)]]

theorem checkHp0_p8_66 : checkHp0Cert (8) 0x48009001040208048001200200 66 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [72,84,87,99,102] hp0Cert_p8_66 = true := by rfl

def hp0Cert_p8_72 : List (List CertTree) :=
[[],[(P 0x726f67646361605e5d)],[(P 0x6f6d),(P 0x6f6d)],[(P 0x666461),(P 0x6f)]]

theorem checkHp0_p8_72 : checkHp0Cert (8) 0x48009001040208048001200200 72 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [84,87,99,102] hp0Cert_p8_72 = true := by rfl

def hp0Cert_p8_84 : List (List CertTree) :=
[[],[(P 0x726f6a67666463)],[(P 0x6f6c6a6964),(P 0x6664)]]

theorem checkHp0_p8_84 : checkHp0Cert (8) 0x48009001040208048001200200 84 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [87,99,102] hp0Cert_p8_84 = true := by rfl

def hp0Cert_p8_87 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p8_87 : checkHp0Cert (8) 0x48009001040208048001200200 87 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [99,102] hp0Cert_p8_87 = true := by rfl

def hp0Cert_p8_99 : List (List CertTree) :=
[[]]

theorem checkHp0_p8_99 : checkHp0Cert (8) 0x48009001040208048001200200 99 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [102] hp0Cert_p8_99 = true := by rfl

def hp0Cert_p8_102 : List (List CertTree) :=
[]

theorem checkHp0_p8_102 : checkHp0Cert (8) 0x48009001040208048001200200 102 (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) [] hp0Cert_p8_102 = true := by rfl

def treeCert_p8 : List (List (List CertTree)) := [hp0Cert_p8_9,hp0Cert_p8_21,hp0Cert_p8_24,hp0Cert_p8_39,hp0Cert_p8_42,hp0Cert_p8_51,hp0Cert_p8_57,hp0Cert_p8_66,hp0Cert_p8_72,hp0Cert_p8_84,hp0Cert_p8_87,hp0Cert_p8_99,hp0Cert_p8_102]

theorem checkTree_p8 : checkForSCert (8) (inExtraK0 (8)) (inExtra (8)) (inLoss (8)) treeCert_p8 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(8 : Int))) = 0x48009001040208048001200200 := by rfl
  have hA : (Nat.land 0x48009001040208048001200200 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x48009001040208048001200200 = [9,21,24,39,42,51,57,66,72,84,87,99,102] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p8
  refine checkForSCertLoop_cons checkHp0_p8_9 ?_
  refine checkForSCertLoop_cons checkHp0_p8_21 ?_
  refine checkForSCertLoop_cons checkHp0_p8_24 ?_
  refine checkForSCertLoop_cons checkHp0_p8_39 ?_
  refine checkForSCertLoop_cons checkHp0_p8_42 ?_
  refine checkForSCertLoop_cons checkHp0_p8_51 ?_
  refine checkForSCertLoop_cons checkHp0_p8_57 ?_
  refine checkForSCertLoop_cons checkHp0_p8_66 ?_
  refine checkForSCertLoop_cons checkHp0_p8_72 ?_
  refine checkForSCertLoop_cons checkHp0_p8_84 ?_
  refine checkForSCertLoop_cons checkHp0_p8_87 ?_
  refine checkForSCertLoop_cons checkHp0_p8_99 ?_
  refine checkForSCertLoop_cons checkHp0_p8_102 ?_
  rfl

end Gk04
