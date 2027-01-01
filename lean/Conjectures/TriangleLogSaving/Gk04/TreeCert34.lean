import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p20_9_15 : List CertTree :=
[]

theorem checkHp1_p20_9_15 : checkKAll (20) (44) 9 15 (Nat.land 0x9008001041248008041008200 (rangeMask 9 15)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_15 = true := by rfl

def hp1Cert_p20_9_24 : List CertTree :=
[]

theorem checkHp1_p20_9_24 : checkKAll (20) (53) 9 24 (Nat.land 0x9008001041248008041008200 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_24 = true := by rfl

def hp1Cert_p20_9_30 : List CertTree :=
[(P 0x7e7b7675706f6c6a696766),(P 0x7b7876757372706f696766)]

theorem checkHp1_p20_9_30 : checkKAll (20) (59) 9 30 (Nat.land 0x9008001041248008041008200 (rangeMask 9 30)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_30 = true := by rfl

def hp1Cert_p20_9_39 : List CertTree :=
[(P 0x817c76706d6a6764),(P 0x7c78767573706a69676660)]

theorem checkHp1_p20_9_39 : checkKAll (20) (68) 9 39 (Nat.land 0x9008001041248008041008200 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_39 = true := by rfl

def hp1Cert_p20_9_51 : List CertTree :=
[(P 0x94766d6a67),(P 0x72706c6a676664)]

theorem checkHp1_p20_9_51 : checkKAll (20) (80) 9 51 (Nat.land 0x9008001041248008041008200 (rangeMask 9 51)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_51 = true := by rfl

def hp1Cert_p20_9_54 : List CertTree :=
[(P 0x817c76706a696764615b5a5855),(B 0x7c76736a6764615b5855 30 (P 0x5a) (X 0x726c635d LeafCert.inExtraK0)),(P 0x736a696766),(B 0x7c76736a6764615855 30 (P 0x5a) (X 0x726c635d LeafCert.inExtraK0)),(B 0x817f7e7c76736d6a6764615b5855514e49 15 (P 0x7b75) (P 0x544b))]

theorem checkHp1_p20_9_54 : checkKAll (20) (83) 9 54 (Nat.land 0x9008001041248008041008200 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_54 = true := by rfl

def hp1Cert_p20_9_57 : List CertTree :=
[(B 0x827c7876736d6a6764615e5b55514f4e4c 24 (P 0x8154) (P 0x6f54)),(B 0x645e5d55 39 (P 0x7e726f6757) (B 0xa3737267 15 D (P 0x665b))),(B 0x9d7e7c7b7673706c6a67 15 (P 0x75) (P 0x60)),(P 0x76736f6c6764),(B 0x786d5e5b55514e4c 39 (P 0x85827e7c76736a6764) (P 0x7b73726c6766605a57)),(B 0x736a67645e5b5855 24 (P 0x6f5d) (B 0x82766f5d 39 (P 0x7260) (P 0x8160)))]

theorem checkHp1_p20_9_57 : checkKAll (20) (86) 9 57 (Nat.land 0x9008001041248008041008200 (rangeMask 9 57)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_57 = true := by rfl

def hp1Cert_p20_9_60 : List CertTree :=
[(B 0x76706a6764615b55524f4c4b49 51 (P 0x5a575148) (P 0x7f7e7c75665748)),(B 0x76709c7f736f6764605b5755524f 15 (B 0 30 (B 0 39 (P 0x54) (X 0x6c5d LeafCert.inExtraK0)) (B 0 39 (P 0x635d) (P 0x54))) (B 0 30 (B 0 39 (P 0x726c5d) (P 0x54)) (B 0 39 (P 0x54) (P 0x635d)))),(P 0x7f767572706a6764605b5755),(P 0x7f767572706a6764605b5755),(B 0xa278766d69675b514c4b49 15 (P 0x60) (P 0x817c66)),(B 0x7c76706a6764615b55524f4b49 51 (P 0x736d60575148) (P 0x7b786f605748)),(B 0x67645e5b55524f4c 30 (B 0xac7f7673706a 15 (B 0x817e7c75 24 (P 0x7b72) (P 0x66)) (B 0 24 (P 0x918a888582) (B 0x81 54 (P 0x6f664e45) (B 0x7b4e45 39 (P 0x6c63) (P 0x54))))) (B 0xac7f 39 (B 0xa67673706a 51 (B 0x6957 15 D (P 0x7c7b7875)) (P 0x57)) (B 0 24 (P 0x918e7e7b76a6938281705d) (B 0x817e7363605d 51 (B 0x7b786957 15 (P 0x704b) (P 0x4b)) (B 0x69 15 (P 0x754ebb786d) (B 0x786f4b 54 (P 0x5448) (P 0x45)))))))]

theorem checkHp1_p20_9_60 : checkKAll (20) (89) 9 60 (Nat.land 0x9008001041248008041008200 (rangeMask 9 60)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_60 = true := by rfl

def hp1Cert_p20_9_66 : List CertTree :=
[(B 0x696663605d 54 (P 0x82766f) (P 0x61)),(P 0x7269666463605e5d),(B 0x5e5d 15 D (P 0x73706d6661)),(B 0xa39c828167 15 (P 0x69) (P 0x66)),(P 0x7269666463605e5d),(B 0x675e55 15 (P 0x82766a64615d5b57) (P 0x706a6664615d5b57)),(B 0x5e4f 54 (B 0x675551 15 (P 0x76736a64615b57) (P 0x7c736a6664615b57)) (B 0x7b5751 24 (P 0x786f6660ac72635d) (B 0 51 (B 0x7672 15 (B 0x786f6d6664 39 (P 0x7e) (P 0x60)) (P 0x64635b5a54)) (B 0x9c937cb1a0977672 30 (B 0x5a 15 D (P 0x69)) (P 0x755a))))),(B 0x696663605d 57 (P 0x675e) (B 0x5e 54 (P 0x61) (P 0x726f)))]

theorem checkHp1_p20_9_66 : checkKAll (20) (95) 9 66 (Nat.land 0x9008001041248008041008200 (rangeMask 9 66)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_66 = true := by rfl

def t_p20_9_72_0 : CertTree := (B 0x4f4c4946403f 60 (B 0x67585542 30 (P 0x82817c787673706d6a645b) (B 0 51 (P 0x82817c787673706d6a645b) (B 0 54 (P 0x9c907cb5af9d7f787064ab61) (B 0x9c766966615a575148 39 (P 0x6d605d) (B 0x725d 24 (P 0x54) (B 0 57 (P 0x4e) (X 0 LeafCert.inExtraK0))))))) (B 0x675b58555242 30 (P 0x8b827c787673706d6a64) (B 0 51 (P 0x8b827c7673706d6a6964) (B 0xb57869 39 (P 0x6457) (P 0x6ca9a397706d)))))
theorem ct_p20_9_72_0 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 15 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_72_0 = true := by rfl
def t_p20_9_72_1 : CertTree := (B 0x4f4e4946 54 (P 0x6f6c66605d5848) (B 0xb15e5d58 39 (P 0x676057b5a3736c6454) (P 0x766fb273a3a2726c67)))
theorem ct_p20_9_72_1 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 24 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_72_1 = true := by rfl
def t_p20_9_72_2 : CertTree := (B 0x584f 15 (P 0x7c78756d6961514c) (B 0x7f7c78695b514c 39 (P 0x67605d5755) (P 0x73726c67605d)))
theorem ct_p20_9_72_2 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_72_2 = true := by rfl
def t_p20_9_72_3 : CertTree := (B 0x817b57 15 (P 0x706d6766) (P 0x6a))
theorem ct_p20_9_72_3 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_72_3 = true := by rfl
def t_p20_9_72_4 : CertTree := (B 0x584f 24 (P 0x7b7669baaba3a29f7055) (B 0x76735b55 39 (P 0x57544c) (P 0x7c7b75726c6967645d54)))
theorem ct_p20_9_72_4 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_72_4 = true := by rfl
def t_p20_9_72_5 : CertTree := (B 0x58 15 (B 0x7c756f6361605d57 24 D (P 0x5e)) (B 0x61 51 (P 0x76736ab1ab9f786d66) (B 0x7566 39 (P 0x76736a676455) (B 0x5d 24 (P 0x726a67646055) (P 0x6a64636055)))))
theorem ct_p20_9_72_5 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 54 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_72_5 = true := by rfl
def t_p20_9_72_6 : CertTree := (B 0x4f4e46 54 (P 0x6f6c66605d5848) (B 0xb15e5d58 39 (P 0x7573726f676057b56c) (B 0x76baa373726c676454 15 (P 0x665751) (P 0x6651))))
theorem ct_p20_9_72_6 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_72_6 = true := by rfl
def t_p20_9_72_7 : CertTree := (B 0x67584f4c4946 30 (B 0x6a645b55 15 (B 0x82787673 24 (P 0x7b72) (P 0x81)) (B 0x78 24 (P 0x817593827f7b) (B 0 57 (P 0x4e45) (P 0x574e)))) (B 0 51 (B 0x7f6a645b55 15 (P 0x817c78767369) (B 0x78 39 (P 0x9d907c7b755d57) (P 0x817e767557))) (B 0 15 (B 0x7869645b55 39 (P 0x827e7673706a4b) (P 0x858257)) (B 0x7869645b554b 39 (P 0x937f7e75706a57) (P 0xb87057)))))
theorem ct_p20_9_72_7 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 60 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_72_7 = true := by rfl
def t_p20_9_72_8 : CertTree := (B 0x4f4c49463f 30 (P 0x8b817e7c7673706a64b1ab6d67615e) (B 0 54 (B 0xab7c6764615855 57 (P 0xaf7b76756a5a) (P 0x9c97968e82755a)) (B 0x58 60 (B 0x675b55514b4842 39 (P 0x7673706d6a645d) (P 0x827c76706d)) (B 0x665a514b4842 39 (P 0xa99c827e7b6d6760) (P 0x7b6ca278a39d827e605d)))))
theorem ct_p20_9_72_8 : checkOneKTree (20) (101) 9 72 0x1041248008041008200 0x1000000000000000200 0x180c324860a4c908944224820 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_72_8 = true := by rfl
def hp1Cert_p20_9_72 : List CertTree := [t_p20_9_72_0,t_p20_9_72_1,t_p20_9_72_2,t_p20_9_72_3,t_p20_9_72_4,t_p20_9_72_5,t_p20_9_72_6,t_p20_9_72_7,t_p20_9_72_8]

theorem checkHp1_p20_9_72 : checkKAll (20) (101) 9 72 (Nat.land 0x9008001041248008041008200 (rangeMask 9 72)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_72 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 9 72)) = 0x1041248008041008200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) = 0x1000000000000000200 := by rfl
  have hRem : (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (20))))) = 0x180c324860a4c908944224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_9_72
  refine checkKAll_of_dirs (cs1 := [t_p20_9_72_4,t_p20_9_72_5,t_p20_9_72_6,t_p20_9_72_7,t_p20_9_72_8]) (aBits := [15,24,30,39]) (bBits := [51,54,57,60,66]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_9_72_0 ?_; refine checkKDirList_cons_tree ct_p20_9_72_1 ?_; refine checkKDirList_cons_tree ct_p20_9_72_2 ?_; refine checkKDirList_cons_tree ct_p20_9_72_3 ?_; rfl
  · refine checkKDirList_cons_tree ct_p20_9_72_4 ?_; refine checkKDirList_cons_tree ct_p20_9_72_5 ?_; refine checkKDirList_cons_tree ct_p20_9_72_6 ?_; refine checkKDirList_cons_tree ct_p20_9_72_7 ?_; refine checkKDirList_cons_tree ct_p20_9_72_8 ?_; rfl

def t_p20_9_87_0 : CertTree := (B 0xb7ab61524c494645403d3a3736 51 (B 0x7c78767067645855 54 (B 0x54 30 D (B 0 57 (B 0 39 (B 0 24 (P 0x5d) (B 0 72 D (P 0x63))) (P 0x4b)) (P 0x51))) (P 0x7554)) (B 0 57 (P 0x8b7e7c767067645855) (B 0 39 (B 0x675855 60 (B 0xac7e60 24 D (P 0x6c)) (B 0x7e 54 (P 0xbb827c765a544e) (P 0x695d5a544e))) (B 0 54 (B 0x675a 60 (P 0x7c7b756f60) (B 0x54b86f 30 (P 0x64635d) (B 0x7cb1827675 24 (P 0x5d) (B 0 66 D (B 0 72 D (X 0 LeafCert.inExtraK0)))))) (B 0xb25a 30 (P 0x7c767567b1aea39d7f) (B 0x75 66 (P 0xa3a07f6d) (B 0x6766 60 (P 0x6f695548) (P 0x817c7670694e))))))))
theorem ct_p20_9_87_0 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 15 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_87_0 = true := by rfl
def t_p20_9_87_1 : CertTree := (B 0x4f49464540 60 (B 0x7f70b1ab6c605d585148 51 (P 0x6f) (P 0x78)) (B 0 54 (B 0x584e 51 (P 0xa67c766f6761) (B 0x61 30 (P 0xa9a39a7e7c756954) (B 0x7c5b 66 (P 0x5a575554514c42) (B 0xb1a276756a665142 57 D (P 0x5a))))) (B 0x584e 39 (B 0x6d 57 (P 0xb1a393819a7c67) (P 0x737267635d55514b)) (B 0 57 (P 0x757270675d514b) (B 0x675d 51 (P 0x7e76736f64636055) (P 0x827f7c767360))))))
theorem ct_p20_9_87_1 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 24 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_87_1 = true := by rfl
def t_p20_9_87_2 : CertTree := (B 0x5e4f4c4945 60 (P 0x52514e48) (B 0 51 (P 0x725db8b5a3787570695a57) (P 0x766a6755c0aeab7f78706961)))
theorem ct_p20_9_87_2 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_87_2 = true := by rfl
def t_p20_9_87_3 : CertTree := (P 0x67605e)
theorem ct_p20_9_87_3 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_87_3 = true := by rfl
def t_p20_9_87_4 : CertTree := (P 0x6157)
theorem ct_p20_9_87_4 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_87_4 = true := by rfl
def t_p20_9_87_5 : CertTree := (B 0 30 (P 0x5a4f) (P 0x5a))
theorem ct_p20_9_87_5 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 54 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_87_5 = true := by rfl
def t_p20_9_87_6 : CertTree := (P 0x67605e)
theorem ct_p20_9_87_6 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_87_6 = true := by rfl
def t_p20_9_87_7 : CertTree := (B 0x60 24 (P 0x5d) (P 0x5d))
theorem ct_p20_9_87_7 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 60 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_87_7 = true := by rfl
def t_p20_9_87_8 : CertTree := (B 0x6d5e4f4c4945 51 (P 0x766f6a6455c0ab7f706761) (B 0xb8b2665a57 60 (P 0x52) (P 0x72a9a37f7870)))
theorem ct_p20_9_87_8 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_87_8 = true := by rfl
def t_p20_9_87_9 : CertTree := (B 0x4f49464540 60 (B 0x7f70b1ab6c605d585148 30 D (B 0 39 D (B 0 57 D (P 0x63)))) (B 0 54 (B 0x584e 51 (P 0xa67c766f676461) (B 0x61 57 (P 0xa081766f67605b55) (P 0x75b2a3a09a817c766f60))) (B 0x584e 39 (B 0x6d 57 (P 0x81736c6355514b) (P 0x755bbab1a38273675d)) (B 0 57 (B 0xb1a3a282736c675e5d 30 (P 0x7c7b78) (P 0x817b)) (P 0x69b2a39482817b736c605d514b)))))
theorem ct_p20_9_87_9 : checkOneKTree (20) (116) 9 87 0x8001041248008041008200 0x8000000000000000000200 0x201904325860a4c908944224800 72 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_87_9 = true := by rfl
def hp1Cert_p20_9_87 : List CertTree := [t_p20_9_87_0,t_p20_9_87_1,t_p20_9_87_2,t_p20_9_87_3,t_p20_9_87_4,t_p20_9_87_5,t_p20_9_87_6,t_p20_9_87_7,t_p20_9_87_8,t_p20_9_87_9]

theorem checkHp1_p20_9_87 : checkKAll (20) (116) 9 87 (Nat.land 0x9008001041248008041008200 (rangeMask 9 87)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_87 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 9 87)) = 0x8001041248008041008200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) = 0x8000000000000000000200 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (20))))) = 0x201904325860a4c908944224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_9_87
  refine checkKAll_of_dirs (cs1 := [t_p20_9_87_4,t_p20_9_87_5,t_p20_9_87_6,t_p20_9_87_7,t_p20_9_87_8,t_p20_9_87_9]) (aBits := [15,24,30,39]) (bBits := [51,54,57,60,66,72]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_9_87_0 ?_; refine checkKDirList_cons_tree ct_p20_9_87_1 ?_; refine checkKDirList_cons_tree ct_p20_9_87_2 ?_; refine checkKDirList_cons_tree ct_p20_9_87_3 ?_; rfl
  · refine checkKDirList_cons_tree ct_p20_9_87_4 ?_; refine checkKDirList_cons_tree ct_p20_9_87_5 ?_; refine checkKDirList_cons_tree ct_p20_9_87_6 ?_; refine checkKDirList_cons_tree ct_p20_9_87_7 ?_; refine checkKDirList_cons_tree ct_p20_9_87_8 ?_; refine checkKDirList_cons_tree ct_p20_9_87_9 ?_; rfl

def hp1Cert_p20_9_96 : List CertTree :=
[(B 0x6660524b48 30 (B 0x75615a544e 39 D (B 0 51 D (B 0 54 D (B 0 57 D (B 0 60 (P 0x76) (B 0 66 D (P 0x8270))))))) (B 0x615a 24 (P 0x75635d544f4e) (B 0x4f 57 (P 0x6a675b4c) (B 0 54 (P 0x76755b4c) (B 0xba75 51 (P 0x645b55) (B 0 60 (P 0x766f) (B 0 66 (B 0x7269 39 (B 0 72 (B 0 87 (P 0x4e) (K 0)) (P 0x5d)) (P 0x7e)) (P 0x7069)))))))),(B 0x6f605a54524e4b4948 30 D (P 0x69634c)),(B 0x615a 57 (P 0x767570) (B 0x7570 39 D (B 0 60 (P 0x64) (B 0 66 D (B 0 72 (P 0x58) (B 0 51 (B 0 54 (P 0x6a) (P 0x6d)) (P 0x7f))))))),(P 0x5a),(P 0x5a),(P 0x605d5a585452),(B 0xae6660524e4b494845 24 (P 0x69635d5a5446) (B 0x5446 72 (P 0x5a4f) (B 0x5d 54 (P 0x7b6d) (B 0 51 (P 0x6f64) (B 0xb16f 30 (B 0x5a 57 (P 0x75) (B 0 39 (B 0 60 (P 0x69) (B 0 66 (K 0) (P 0x63))) (P 0x6c))) (P 0x615a))))))]

theorem checkHp1_p20_9_96 : checkKAll (20) (125) 9 96 (Nat.land 0x9008001041248008041008200 (rangeMask 9 96)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 96)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 96)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_96 = true := by rfl

def t_p20_9_99_0 : CertTree := (B 0x61524c4946403d3a3734312b28 51 (B 0x7f6d6a67645e58554f 24 (B 0x4530 39 (B 0x813f 30 (B 0 54 (P 0x63) (B 0 60 (B 0 66 (B 0 57 (P 0x5a) (B 0 72 (B 0 87 D (X 0 LeafCert.inExtraK0)) (P 0x42))) (P 0x48)) (P 0x4e))) (P 0x36)) (P 0x723f)) (P 0x817c764530)) (B 0 57 (B 0x7f6d6a67645e58554f 24 (B 0x4530 39 (B 0x813f 30 (B 0 54 (P 0x63) (B 0 60 (P 0x57) (P 0x4e))) (P 0x36)) (P 0x723f)) (P 0x817c764530)) (B 0 87 (B 0x5b2d 39 (P 0x5d57543f) (B 0x6d67 24 (B 0x584530 72 (P 0x57543c) (B 0x9773 30 (P 0x787236) (P 0x635e36))) (B 0x5830 30 (P 0x9d755e4b) (P 0x9d977f5e36)))) (B 0xb76d5b552d 24 (B 0x584530 66 (P 0x7c766f67645e) (B 0 30 (P 0x665e5a) (P 0x7c7667645e5a36))) (B 0x584530 72 (B 0x6460513c 30 (P 0x4b) (P 0x36)) (P 0x9d75643c))))))
theorem ct_p20_9_99_0 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 15 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_99_0 = true := by rfl
def t_p20_9_99_1 : CertTree := (B 0x3d3a393734 72 (B 0x5b5855514f4c4948463c 30 (P 0x5a4b) (B 0x82645e 39 D (P 0x6a))) (B 0x46 66 (B 0xc757514e4842 60 (P 0x5552) (B 0xc1ba7e6d6c5d 30 (P 0x4b4940) (P 0xa3948278))) (B 0x4c 60 (P 0x706cb8b55d554fc6bd5b58575248) (B 0x5748 51 (P 0x7b766fb269c1b7aeab9f7f787364) (B 0 57 (B 0x827f736051 30 (P 0x706f6a615a4036) (P 0x55544e4b454036)) (B 0x5b51 30 (P 0x66645a58554b40) (B 0x5e4f4036 54 (B 0xc77c4e 39 (X 0xc1b294766349 LeafCert.inExtraK0) (K 0xc1bd81635854)) (B 0xc77c764e 39 (P 0xb272676349) (P 0x7267635854)))))))))
theorem ct_p20_9_99_1 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 24 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_99_1 = true := by rfl
def t_p20_9_99_2 : CertTree := (B 0x614f45403d3a3937 72 (P 0x6663605a5754514b46423c) (B 0x46 66 (P 0x826d6a645e5b5a57554c4942) (B 0x645a574c42 54 (B 0x908e8b7e6c584e 57 D (P 0x66)) (P 0x766d6c63584e))))
theorem ct_p20_9_99_2 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_99_2 = true := by rfl
def t_p20_9_99_3 : CertTree := (B 0x674f464540 66 (P 0x645a5742) (B 0x6d6a64574c42 54 (P 0x90817b584e) (B 0x94817b584e 51 (P 0x63) (B 0 57 D (B 0 60 (P 0x52) (X 0 LeafCert.inExtraK0))))))
theorem ct_p20_9_99_3 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_99_3 = true := by rfl
def t_p20_9_99_4 : CertTree := (P 0x57)
theorem ct_p20_9_99_4 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_9_99_4 = true := by rfl
def t_p20_9_99_5 : CertTree := (P 0x57)
theorem ct_p20_9_99_5 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_99_5 = true := by rfl
def t_p20_9_99_6 : CertTree := (P 0x585554524f4c49)
theorem ct_p20_9_99_6 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 60 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_99_6 = true := by rfl
def t_p20_9_99_7 : CertTree := (P 0x645a574f494645)
theorem ct_p20_9_99_7 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_99_7 = true := by rfl
def t_p20_9_99_8 : CertTree := (B 0x514f48 60 (P 0x5b5855) (B 0xa67b78b2af6c 66 (P 0x6d6a4c) (P 0x66634c)))
theorem ct_p20_9_99_8 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 72 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_99_8 = true := by rfl
def t_p20_9_99_9 : CertTree := (B 0x554f4c4946403d3a393734 39 (B 0x4e483f 24 (P 0x57) (B 0x5b585445 30 (P 0x574b) (P 0x635e))) (B 0 24 (B 0x30 72 (P 0x5d5b5857543c) (B 0xc167 30 (P 0x7573aeaba8a2696136) (B 0xaeab6964635e36 54 (P 0x7c7372) (P 0x7c7372)))) (B 0x5b584530 72 (P 0x5d57544e483c) (B 0 30 (B 0x64615e 54 (P 0x4bd0764e) (P 0xd07b764e)) (B 0x645e36 57 (P 0x7b6a) (P 0x5d57b8b57b))))))
theorem ct_p20_9_99_9 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 87 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_99_9 = true := by rfl
def t_p20_9_99_10 : CertTree := (B 0x4946403d3a3937342e2b2a28 15 (B 0x5233 30 (P 0x69615d5754514e36) (B 0x61 54 (B 0x7c6d6a67645b58554f4c 66 (P 0x4542) (P 0x7542)) (B 0 57 (B 0x7c6d6a67645b58554f4c 66 (P 0x4542) (P 0x4e42)) (B 0 51 (B 0x7c755e554c 66 (P 0x5a42) (P 0x6a696766645a42)) (B 0xb75db8afac75 87 (P 0x5551) (B 0x55 66 (P 0x6966) (P 0x6d69))))))) (P 0x605d575452514e4b27))
theorem ct_p20_9_99_10 : checkOneKTree (20) (128) 9 99 0x9008001041248008041008200 0x8000000000000000000000200 0x304a0190c325860a4c908944224800 96 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_9_99_10 = true := by rfl
def hp1Cert_p20_9_99 : List CertTree := [t_p20_9_99_0,t_p20_9_99_1,t_p20_9_99_2,t_p20_9_99_3,t_p20_9_99_4,t_p20_9_99_5,t_p20_9_99_6,t_p20_9_99_7,t_p20_9_99_8,t_p20_9_99_9,t_p20_9_99_10]

theorem checkHp1_p20_9_99 : checkKAll (20) (128) 9 99 (Nat.land 0x9008001041248008041008200 (rangeMask 9 99)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_9_99 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 9 99)) = 0x9008001041248008041008200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) = 0x8000000000000000000000200 := by rfl
  have hRem : (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 99)) (20))))) = 0x304a0190c325860a4c908944224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_9_99
  refine checkKAll_of_dirs (cs1 := [t_p20_9_99_5,t_p20_9_99_6,t_p20_9_99_7,t_p20_9_99_8,t_p20_9_99_9,t_p20_9_99_10]) (aBits := [15,24,30,39,51]) (bBits := [57,60,66,72,87,96]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_9_99_0 ?_; refine checkKDirList_cons_tree ct_p20_9_99_1 ?_; refine checkKDirList_cons_tree ct_p20_9_99_2 ?_; refine checkKDirList_cons_tree ct_p20_9_99_3 ?_; refine checkKDirList_cons_tree ct_p20_9_99_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_p20_9_99_5 ?_; refine checkKDirList_cons_tree ct_p20_9_99_6 ?_; refine checkKDirList_cons_tree ct_p20_9_99_7 ?_; refine checkKDirList_cons_tree ct_p20_9_99_8 ?_; refine checkKDirList_cons_tree ct_p20_9_99_9 ?_; refine checkKDirList_cons_tree ct_p20_9_99_10 ?_; rfl

def hp0Cert_p20_9 : List (List CertTree) := [hp1Cert_p20_9_15,hp1Cert_p20_9_24,hp1Cert_p20_9_30,hp1Cert_p20_9_39,hp1Cert_p20_9_51,hp1Cert_p20_9_54,hp1Cert_p20_9_57,hp1Cert_p20_9_60,hp1Cert_p20_9_66,hp1Cert_p20_9_72,hp1Cert_p20_9_87,hp1Cert_p20_9_96,hp1Cert_p20_9_99]

theorem checkHp0_p20_9 : checkHp0Cert (20) 0x9008001041248008041008200 9 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [15,24,30,39,51,54,57,60,66,72,87,96,99] hp0Cert_p20_9 = true := by
  unfold hp0Cert_p20_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_9_99 ?_
  rfl

def hp1Cert_p20_15_24 : List CertTree :=
[]

theorem checkHp1_p20_15_24 : checkKAll (20) (59) 15 24 (Nat.land 0x9008001041248008041008200 (rangeMask 15 24)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_24 = true := by rfl

def hp1Cert_p20_15_30 : List CertTree :=
[(P 0x8b7e7c7875706f6d)]

theorem checkHp1_p20_15_30 : checkKAll (20) (65) 15 30 (Nat.land 0x9008001041248008041008200 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_30 = true := by rfl

def hp1Cert_p20_15_39 : List CertTree :=
[(P 0x7b7572706f6d6a69676660),(P 0x7e7c7572706f6d6c69676660)]

theorem checkHp1_p20_15_39 : checkKAll (20) (74) 15 39 (Nat.land 0x9008001041248008041008200 (rangeMask 15 39)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_39 = true := by rfl

def hp1Cert_p20_15_51 : List CertTree :=
[(B 0x766d64615d5b 30 (P 0xa09a817f7c78755a) (P 0x7f7c786a5a)),(P 0x7b787572706d6a696661605b),(B 0x827f7e706f6d6a6766645b 30 (P 0x63605a) (P 0x7b605a))]

theorem checkHp1_p20_15_51 : checkKAll (20) (86) 15 51 (Nat.land 0x9008001041248008041008200 (rangeMask 15 51)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_51 = true := by rfl

def hp1Cert_p20_15_54 : List CertTree :=
[(P 0x918b82817f7e7c736d6961605b5a5855514f),(P 0x75726f6d6c6a6961605d5b5a5855),(P 0x7c7b726f6d6c6a6961605d5b5a5855),(B 0x7f706d6a64615b58514f4c4b 24 (P 0x91827e7c734e) (P 0x729d7e664e))]

theorem checkHp1_p20_15_54 : checkKAll (20) (89) 15 54 (Nat.land 0x9008001041248008041008200 (rangeMask 15 54)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_54 = true := by rfl

def hp1Cert_p20_15_57 : List CertTree :=
[(B 0x7f736a615e5b555251 30 (P 0x7e7b76756f6d6967) (P 0x7e7c7b7875665a54)),(P 0x7b78767573706d6967666461605b55),(P 0x706d63605e),(B 0x8e88827f7c76706d6a67615e5b5552514c 24 (P 0x7b6f4e) (P 0x6f694e)),(P 0x8e8b8882817f7c73706d6a67615e5b5855)]

theorem checkHp1_p20_15_57 : checkKAll (20) (92) 15 57 (Nat.land 0x9008001041248008041008200 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_57 = true := by rfl

def hp1Cert_p20_15_60 : List CertTree :=
[(P 0x7f7e7c76756d66645d5755),(B 0x827c66615d 24 (P 0x7e786c695b) (B 0x765b 39 (P 0x6f60) (X 0 (LeafCert.inExtraNotLoss 0 1 [(-31,-2),(-9,1),(6,-2)])))),(B 0x766d66645d57 30 (P 0x978e81615b) (B 0x817eab7f7869615a 39 (P 0x67) (K 0))),(P 0x7876756f6c6963),(B 0x5552 54 (B 0x82817f7c73706d6a64615e5b 30 (B 0x5a 39 (P 0x6c) (P 0x6c)) (P 0x755a)) (B 0x7b6f6c6966605d5a5751 30 (P 0x61) (P 0x7c)))]

theorem checkHp1_p20_15_60 : checkKAll (20) (95) 15 60 (Nat.land 0x9008001041248008041008200 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_60 = true := by rfl

def hp1Cert_p20_15_66 : List CertTree :=
[(B 0x5e524f4e4c 39 (P 0xa0827f7e7c766aa273706d6755) (B 0 51 (B 0xa081766d645755 30 (P 0x614b) (P 0x6f6c6a694b)) (P 0x75a57f726963a9a06f6d57))),(B 0x827c78756a6966615b5a52514f4c 24 (P 0x6355) (B 0x7f7255 39 (P 0x5d) (K 0))),(B 0x6ab1ab826757 24 (P 0x72706c) (P 0x6f6c5d)),(B 0x7c786a69615b52514f4c 24 (P 0x706d66605e5d55) (B 0x7f7266605e55 39 (P 0x64) (K 0))),(B 0xb1615b584f4c 24 (P 0x948b7c6db5ac9c887f76735e) (B 0x82766a5e51 51 (B 0x8b7f7e7c706d66 30 (P 0x60) (P 0x4b)) (B 0x66 30 (P 0x5a4b) (P 0x7b968a7f7e6f604b)))),(B 0x5e52514e4c 39 (P 0xa08a888173706d6755) (P 0x76726f6c66afa99c8281b1a56d67)),(B 0x5b55524f4c 30 (P 0x918e8b8882817f7c7673706d6a615e) (B 0 51 (P 0x918e8b8882817f7c7673706d6a615e) (B 0 54 (B 0x615148 39 (P 0xa39d96827f7c766d6a) (B 0x96766d57 24 (P 0x82817f7ca39d6a64) (P 0x9d78726f6c6a6454))) (B 0x9d7c6a6148 39 (B 0x6057 24 (P 0x6463) (P 0x6d6c66634e)) (P 0x82787673706d635a57)))))]

theorem checkHp1_p20_15_66 : checkKAll (20) (101) 15 66 (Nat.land 0x9008001041248008041008200 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_66 = true := by rfl

def t_p20_15_72_0 : CertTree := (B 0x4c463d 54 (B 0x61 60 (B 0xb75b5855523f 51 (P 0xaf8e8b827f7e7c76736d6a6448) (B 0x7c766d645748 30 (P 0x75726c69) (P 0x6f6a69))) (B 0x3f 51 (B 0x7658b77f645b5148 30 (P 0x736a69) (P 0xa9a67e7869)) (B 0x5b 30 (B 0xb8786a69644f 57 (P 0x6f6660555142) (B 0x8b827c706660555142 39 (X 0 LeafCert.inExtraK0) (P 0x4b))) (B 0x997f7c787364 39 (P 0x5abbb57e7b6c6a5e4f4e) (B 0xa68276726c4ec19c816354 57 (P 0x5142) (P 0x5a42)))))) (B 0x5845 60 (B 0x523f 51 (B 0xb76d645b48 30 (P 0x736a696761) (B 0x61 57 (P 0x947f7e7c7b78736a675542) (P 0x7b787675665a57514e42))) (B 0x5748 30 (B 0x6964615b4f 39 (P 0x78726d6c6a675a554b) (P 0x5e5d5a544b)) (B 0x6c69615a 39 (P 0x6766645b4f) (P 0x7372666463605d544b)))) (B 0x61524e3f 51 (B 0x7cb77f6d645b5148 30 (P 0x67) (P 0x766f6a69)) (B 0x6a5b 30 (B 0xa07c7869644f 39 (P 0x67635554) (P 0x6f6d6c635e54)) (B 0x997f7c787364 57 (P 0x55514f42) (P 0x9a91827e7b76665a42))))))
theorem ct_p20_15_72_0 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 24 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_72_0 = true := by rfl
def t_p20_15_72_1 : CertTree := (B 0x7870646155524f4c46 39 (P 0x827c7bab75736d6a675e) (P 0xa09d9a7e7b7367))
theorem ct_p20_15_72_1 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_72_1 = true := by rfl
def t_p20_15_72_2 : CertTree := (P 0x82a393817e7b6d6a605b5452514f4e4c)
theorem ct_p20_15_72_2 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_72_2 = true := by rfl
def t_p20_15_72_3 : CertTree := (B 0xaca37c786f6d64615b5852 30 (P 0x7f756c) (P 0x6a60))
theorem ct_p20_15_72_3 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_72_3 = true := by rfl
def t_p20_15_72_4 : CertTree := (B 0x7661584f4e4c46 39 (P 0x87827e7c73706d6a5b55) (B 0 30 (P 0x78726d6c6a675a55544b) (B 0x91827c72706c5d5a554b 51 (P 0x665b51) (P 0x64636051))))
theorem ct_p20_15_72_4 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 54 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_72_4 = true := by rfl
def t_p20_15_72_5 : CertTree := (B 0xac7b7670646155524f4c46 39 (P 0x6a635e54) (P 0x82817c736d6c67))
theorem ct_p20_15_72_5 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_72_5 = true := by rfl
def t_p20_15_72_6 : CertTree := (B 0x524f46 54 (B 0x6d615b585545 51 (P 0x7e7c7673706a6448) (B 0x7c76645748 30 (P 0x7e7b7370) (P 0x7e786c6a69))) (B 0x5845 51 (B 0xab6d6448 39 (P 0x5e5d5a5754) (P 0x726f6c66635d5a5754)) (B 0x76665b5748 39 (P 0x726d696763605d5a54) (B 0x726d634b 57 (P 0x7c7b756051) (P 0x7b736c60514e)))))
theorem ct_p20_15_72_6 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 60 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_72_6 = true := by rfl
def t_p20_15_72_7 : CertTree := (B 0x55524f4c46 30 (B 0x88827f7c706d6a6764615b58 24 (B 0x45 57 (B 0 51 (P 0x51) (B 0 60 (P 0x57) (P 0x48))) (P 0x4b)) (P 0x6c45)) (B 0 57 (P 0x8b827f7c7875706d6a6764615b58) (B 0x4b 51 (B 0xb5a07f706d6a67615b58 60 (B 0x695a 24 (B 0 54 (P 0x4e) (B 0 39 (X 0 LeafCert.inExtraK0) (P 0x54))) (P 0x45)) (P 0x48)) (B 0x6651 60 (B 0x605b5a 24 (P 0x93908e817f69645845) (B 0x6a645845 54 (P 0x7b78767561) (P 0x726f69615d4e))) (P 0x78756c696463605d5b5748)))))
theorem ct_p20_15_72_7 : checkOneKTree (20) (107) 15 72 0x1041248008041008000 0x1000000000000008000 0x20180c324860a4c908164224824 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_72_7 = true := by rfl
def hp1Cert_p20_15_72 : List CertTree := [t_p20_15_72_0,t_p20_15_72_1,t_p20_15_72_2,t_p20_15_72_3,t_p20_15_72_4,t_p20_15_72_5,t_p20_15_72_6,t_p20_15_72_7]

theorem checkHp1_p20_15_72 : checkKAll (20) (107) 15 72 (Nat.land 0x9008001041248008041008200 (rangeMask 15 72)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_72 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 15 72)) = 0x1041248008041008000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) = 0x1000000000000008000 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (20))))) = 0x20180c324860a4c908164224824 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_15_72
  refine checkKAll_of_dirs (cs1 := [t_p20_15_72_3,t_p20_15_72_4,t_p20_15_72_5,t_p20_15_72_6,t_p20_15_72_7]) (aBits := [24,30,39]) (bBits := [51,54,57,60,66]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_15_72_0 ?_; refine checkKDirList_cons_tree ct_p20_15_72_1 ?_; refine checkKDirList_cons_tree ct_p20_15_72_2 ?_; rfl
  · refine checkKDirList_cons_tree ct_p20_15_72_3 ?_; refine checkKDirList_cons_tree ct_p20_15_72_4 ?_; refine checkKDirList_cons_tree ct_p20_15_72_5 ?_; refine checkKDirList_cons_tree ct_p20_15_72_6 ?_; refine checkKDirList_cons_tree ct_p20_15_72_7 ?_; rfl

def hp1Cert_p20_15_87 : List CertTree :=
[(B 0x524c4946403d3733 30 (B 0x6d64615e5b58554f 72 (B 0 39 (B 0x947b75736c3f 66 (P 0x3c) (P 0x573c)) (P 0x7e7c7b75736c3f)) (P 0x75736a6945423f36)) (B 0 72 (B 0x6d6a64615e5b58554f45423f36 39 (P 0x7b6c4b) (P 0x736c4b)) (B 0x4f 39 (B 0x6d6a645e5b58553f 60 (P 0x82817c7642) (B 0x42 51 (P 0x60574b) (B 0xc1574b 54 (B 0x827c 57 (P 0x5d) (P 0x5a)) (P 0x54)))) (B 0x583f 60 (B 0x6c42 51 (P 0x6a635d5a54b8afab7c6d4b) (B 0x7864ab6d4b 54 (P 0x82817c7b73706361) (P 0xa69d9c9691817c7b))) (B 0x6c5b42 51 (P 0xb29c949381766d64604b) (B 0xb2a982786d644b 54 (B 0x7c7661 57 (P 0x6a) (P 0x67)) (P 0x75726961))))))),(B 0x64615b5855524f4c4946 66 (P 0x6d6a514e48) (B 0x6a 57 (P 0xa07b7351) (B 0x7551 54 (P 0x827c54) (P 0x6c5a54)))),(B 0x5855524c4640 57 (B 0x6aab6d665e5145 30 (P 0x7e645d) (P 0x5d)) (B 0 54 (P 0x9a93817c7b706d5b514f48) (B 0 30 (B 0x7b736d645b514f 51 (P 0x5d4e4b) (P 0x6f4b)) (B 0x7b6c6a514f 51 (P 0xaf97827f7066644b) (P 0xa3827f7372706d66644b))))),(P 0x7b767567615d5b5a55),(P 0x6d6a66615e5b585552),(B 0x6d5855524946 30 (P 0x827e7b78706964615b4f) (B 0x70694f 51 (P 0x66644b) (P 0x7c78766f6c64574b))),(B 0x524c49403d 57 (P 0x5e5d5a45) (B 0 30 (P 0x75706d6a615b58554f) (B 0x514f 51 (B 0xa07f706d6a615b5855 39 (P 0x6c574b3f) (P 0x5a574b3f)) (B 0x7f 39 (B 0x584b3f 54 (P 0xa97c75736d665b5548) (P 0x9a706ab17e787266634e48)) (P 0xacaba599736a66584b3f))))),(B 0x64615b5855524f4c4946 66 (P 0x6d6a514e48) (B 0x6a 57 (P 0x7c78757351) (B 0x51 54 (P 0x91907c5a) (P 0x7372706d5a))))]

theorem checkHp1_p20_15_87 : checkKAll (20) (122) 15 87 (Nat.land 0x9008001041248008041008200 (rangeMask 15 87)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_87 = true := by rfl

def t_p20_15_96_0 : CertTree := (B 0xb266605d4b494845403c39 30 D (B 0x5a3d 57 (P 0xa8a39d978b7c) (B 0 54 (P 0x6158) (B 0x58 66 (P 0x72696155) (B 0xa36f6c61554c 51 (B 0x64 39 (P 0x6a) (B 0 60 (P 0x52) (B 0 72 (P 0x46) (X 0 LeafCert.inExtraK0)))) (P 0x7664))))))
theorem ct_p20_15_96_0 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 24 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_96_0 = true := by rfl
def t_p20_15_96_1 : CertTree := (B 0x664842403d39 57 (B 0x75 54 (B 0x7c7b 24 (B 0xa3826f5d4f 66 (P 0x7f7869) (B 0x69ba78 39 (B 0 72 (P 0x46) (P 0x64)) (P 0x55))) (B 0x826d4f 39 (P 0x6f6c5b55) (B 0x6f 72 (P 0x463f) (P 0x645d)))) (B 0xc1b28b827c6f605a51 24 (P 0x584f) (P 0x584f))) (B 0x75 54 (B 0x826f5a54c1bb8b7c6051 24 (P 0x584f) (P 0x584f)) (B 0 24 (B 0x5d4f 66 (B 0x72695e5a4b45 39 (P 0x55) (B 0 72 (P 0x676463) (P 0x46))) (B 0 72 (P 0x64ba78635e5a544e) (B 0 39 (P 0x67605e) (P 0x6f6c5e5a4b463f)))) (B 0x4f 72 (B 0x63aca997826c60544e 39 (P 0x55) (P 0x46)) (B 0 39 (P 0x5e5d5a544b46453f) (B 0x5546 51 (B 0x6f 60 (B 0x6a5b52 66 (X 0 (LeafCert.inExtraNotLoss 0x200000008001000800000020004000 3 [(-52,4),(-37,-1),(-24,-5),(-9,1)])) (P 0x70635a4c45)) (B 0xb4b29d9481766a5b5a4b 66 (P 0x4c) (K 0))) (B 0 60 (B 0xb4764b 66 (P 0x7f78726a5b5a) (P 0x7e726a63615b5a4c45)) (B 0x524b 66 (X 0x968178726a69635b5a LeafCert.inExtraK0) (P 0xb2a59d7f72706a635b5a45)))))))))
theorem ct_p20_15_96_1 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_96_1 = true := by rfl
def t_p20_15_96_2 : CertTree := (B 0x6748 24 (B 0x5e4f 54 (P 0xa09a7b) (P 0xb2b1a57b6d)) (P 0x6abab4ab7b6d645e544f))
theorem ct_p20_15_96_2 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_96_2 = true := by rfl
def t_p20_15_96_3 : CertTree := (B 0x7f786d69615a574f4c 24 (B 0x6f 39 (P 0x63) (P 0x6a63)) (P 0x5b54))
theorem ct_p20_15_96_3 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_96_3 = true := by rfl
def t_p20_15_96_4 : CertTree := (P 0xab9f9790827c75)
theorem ct_p20_15_96_4 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 54 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_96_4 = true := by rfl
def t_p20_15_96_5 : CertTree := (B 0x9775 24 (P 0x5e5d) (P 0x605d))
theorem ct_p20_15_96_5 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_96_5 = true := by rfl
def t_p20_15_96_6 : CertTree := (B 0x615a574f4c 24 (B 0x7f786f645e 39 (P 0x63) (P 0x6a63)) (P 0x5b54))
theorem ct_p20_15_96_6 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 60 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_96_6 = true := by rfl
def t_p20_15_96_7 : CertTree := (B 0xac664f48 39 (P 0x61605d) (B 0x6da860 24 (P 0x6154) (B 0 54 (P 0xb2a59d9c87827c63) (B 0 57 (P 0x55544e) (B 0 60 (B 0x7e4c 51 (P 0x5b54524b) (X 0xa37f767270695b4b LeafCert.inExtraK0)) (B 0x9c7e 51 (P 0x5b544b) (P 0x615b54524c4b)))))))
theorem ct_p20_15_96_7 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_96_7 = true := by rfl
def t_p20_15_96_8 : CertTree := (B 0x6748 66 (P 0x514f4c) (B 0x66614c 24 (P 0x54524f) (B 0xa37b64 54 (P 0x6a5b5552) (B 0 57 (P 0x6a5d5b55) (P 0x7e726c5d5a55)))))
theorem ct_p20_15_96_8 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 72 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_96_8 = true := by rfl
def t_p20_15_96_9 : CertTree := (B 0xc6b266605d4b4948453c39 30 D (B 0x5a3d 54 (P 0x918b7c) (B 0 57 (B 0x907c75 39 (P 0x6c5e) (P 0x58)) (P 0xa575))))
theorem ct_p20_15_96_9 : checkOneKTree (20) (131) 15 96 0x1008001041248008041008000 0x1000000000000000000008000 0x204a0090c325860a4c908164224000 87 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_96_9 = true := by rfl
def hp1Cert_p20_15_96 : List CertTree := [t_p20_15_96_0,t_p20_15_96_1,t_p20_15_96_2,t_p20_15_96_3,t_p20_15_96_4,t_p20_15_96_5,t_p20_15_96_6,t_p20_15_96_7,t_p20_15_96_8,t_p20_15_96_9]

theorem checkHp1_p20_15_96 : checkKAll (20) (131) 15 96 (Nat.land 0x9008001041248008041008200 (rangeMask 15 96)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_96 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 15 96)) = 0x1008001041248008041008000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) = 0x1000000000000000000008000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 96)) (20))))) = 0x204a0090c325860a4c908164224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_15_96
  refine checkKAll_of_dirs (cs1 := [t_p20_15_96_5,t_p20_15_96_6,t_p20_15_96_7,t_p20_15_96_8,t_p20_15_96_9]) (aBits := [24,30,39,51,54]) (bBits := [57,60,66,72,87]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_15_96_0 ?_; refine checkKDirList_cons_tree ct_p20_15_96_1 ?_; refine checkKDirList_cons_tree ct_p20_15_96_2 ?_; refine checkKDirList_cons_tree ct_p20_15_96_3 ?_; refine checkKDirList_cons_tree ct_p20_15_96_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_p20_15_96_5 ?_; refine checkKDirList_cons_tree ct_p20_15_96_6 ?_; refine checkKDirList_cons_tree ct_p20_15_96_7 ?_; refine checkKDirList_cons_tree ct_p20_15_96_8 ?_; refine checkKDirList_cons_tree ct_p20_15_96_9 ?_; rfl

def t_p20_15_99_0 : CertTree := (B 0x5246403d3431 57 (B 0xc17655bdba615e4f 72 (P 0x827f7e7c6d6a675b58) (B 0x67 51 (P 0x827f7e7c6d6a5b58) (B 0 54 (P 0x827f7e7c6d6a5b58) (B 0 66 (P 0x6aaba9a67f6648) (B 0xa97c6648 60 (P 0x4e) (P 0x5a585754)))))) (B 0 66 (B 0x61554f4c4948 51 (P 0xaf766d6a675e5b58) (B 0xc1a8767066 30 (P 0x42) (B 0x5b36 87 (P 0x6a675851) (B 0x5133 39 (P 0x64544b) (B 0x544b 54 D (B 0 60 D (B 0 72 D (X 0 LeafCert.inExtraK0)))))))) (B 0x48 39 (B 0x554f4c49 87 (B 0x6d453f 51 (P 0xd367665b583c) (P 0xd3ca7fae6f)) (B 0x583f3c33 30 (P 0x5b5a5742) (P 0x7b6d67645e5b4b))) (B 0 87 (B 0x3cd349453f 51 (B 0x786f6766615b58554f4c 54 (P 0x5d) (P 0x5a)) (B 0x6661 30 (P 0xaeaba27569554f4c36) (B 0x6f67b169635e5b36 54 (P 0x6d6c5d) (P 0xaf6c5a)))) (B 0x493c33 51 (B 0x6f61 30 (B 0x5e5b5536 72 (B 0x58514f4b42 54 D (P 0x81)) (P 0x605a58514b4542)) (P 0x5aaf7b6d5e5b5855514c36)) (B 0xab9f6f6661 30 (P 0x82786d5e58554f4c36) (B 0x7b5e5536 72 (P 0xb7ac9a7e754e) (B 0xc17e584e 54 (P 0x7263) (P 0x6d63)))))))))
theorem ct_p20_15_99_0 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 24 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_99_0 = true := by rfl
def t_p20_15_99_1 : CertTree := (B 0x5b524f494645403d3c 39 (B 0x67645e58554c4b3f 66 (P 0xb266) (P 0x7054)) (B 0x55 66 (B 0x514b48 51 (P 0x8e7f75706d6157) (P 0x9682786d6357)) (B 0x5e 51 (P 0x7f787566baae706d614b) (B 0xba9d78706661574b 54 (B 0x63 60 (P 0x5d54) (P 0x4e)) (P 0x7b63)))))
theorem ct_p20_15_99_1 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_99_1 = true := by rfl
def t_p20_15_99_2 : CertTree := (P 0x7b67645e5b5855524f4c)
theorem ct_p20_15_99_2 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_99_2 = true := by rfl
def t_p20_15_99_3 : CertTree := (P 0x6f6d6963615e5b58524f4c)
theorem ct_p20_15_99_3 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_15_99_3 = true := by rfl
def t_p20_15_99_4 : CertTree := (B 0x8782665e5b55524f4c49 51 (P 0x6361574b) (P 0x6d69614b))
theorem ct_p20_15_99_4 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_99_4 = true := by rfl
def t_p20_15_99_5 : CertTree := (B 0x5b5855524f4c494645 57 (P 0x7367605d51) (P 0xac67605d51))
theorem ct_p20_15_99_5 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 72 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_99_5 = true := by rfl
def t_p20_15_99_6 : CertTree := (B 0x524f494645403d3c34 39 (B 0x58554c3f 30 (B 0x5e36 57 (P 0x7873706a5b) (B 0xab9f75 66 (P 0x48) (B 0x70 51 (P 0x66) (P 0x6c574b)))) (B 0x7b5e5b36 66 (P 0x6a676648) (B 0x48 51 (B 0x70 54 (P 0x7f7367) (P 0xbb6f)) (P 0x7e63574b)))) (B 0x553f 51 (P 0x676461584c4b) (B 0x614b 30 (B 0xba7536 66 (P 0x5d5b575448) (P 0x7c70665e5b57)) (B 0x5b574c36 54 (P 0x97967c7b75) (P 0xa9947b)))))
theorem ct_p20_15_99_6 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 87 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_99_6 = true := by rfl
def t_p20_15_99_7 : CertTree := (B 0x57524b48454239 24 (P 0x6c696663605d5a54514e46) (B 0x46 30 (P 0x8275696663605d5a5451) (B 0x5a 87 (P 0x756966635d5b545149) (B 0x54514c49 39 (P 0x63605d55) (B 0x55 72 (P 0x6a676360) (B 0xb76360 66 (P 0x665e) (P 0x7270)))))))
theorem ct_p20_15_99_7 : checkOneKTree (20) (134) 15 99 0x9008001041248008041008000 0x8000000000000000000008000 0x304a0190c325860a4c908164220000 96 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_15_99_7 = true := by rfl
def hp1Cert_p20_15_99 : List CertTree := [t_p20_15_99_0,t_p20_15_99_1,t_p20_15_99_2,t_p20_15_99_3,t_p20_15_99_4,t_p20_15_99_5,t_p20_15_99_6,t_p20_15_99_7]

theorem checkHp1_p20_15_99 : checkKAll (20) (134) 15 99 (Nat.land 0x9008001041248008041008200 (rangeMask 15 99)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_15_99 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 15 99)) = 0x9008001041248008041008000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) = 0x8000000000000000000008000 := by rfl
  have hRem : (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 99)) (20))))) = 0x304a0190c325860a4c908164220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_15_99
  refine checkKAll_of_dirs (cs1 := [t_p20_15_99_4,t_p20_15_99_5,t_p20_15_99_6,t_p20_15_99_7]) (aBits := [24,30,39,51,54]) (bBits := [60,66,72,87,96]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_15_99_0 ?_; refine checkKDirList_cons_tree ct_p20_15_99_1 ?_; refine checkKDirList_cons_tree ct_p20_15_99_2 ?_; refine checkKDirList_cons_tree ct_p20_15_99_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p20_15_99_4 ?_; refine checkKDirList_cons_tree ct_p20_15_99_5 ?_; refine checkKDirList_cons_tree ct_p20_15_99_6 ?_; refine checkKDirList_cons_tree ct_p20_15_99_7 ?_; rfl

def hp0Cert_p20_15 : List (List CertTree) := [hp1Cert_p20_15_24,hp1Cert_p20_15_30,hp1Cert_p20_15_39,hp1Cert_p20_15_51,hp1Cert_p20_15_54,hp1Cert_p20_15_57,hp1Cert_p20_15_60,hp1Cert_p20_15_66,hp1Cert_p20_15_72,hp1Cert_p20_15_87,hp1Cert_p20_15_96,hp1Cert_p20_15_99]

theorem checkHp0_p20_15 : checkHp0Cert (20) 0x9008001041248008041008200 15 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [24,30,39,51,54,57,60,66,72,87,96,99] hp0Cert_p20_15 = true := by
  unfold hp0Cert_p20_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_15_99 ?_
  rfl

def hp1Cert_p20_24_30 : List CertTree :=
[]

theorem checkHp1_p20_24_30 : checkKAll (20) (74) 24 30 (Nat.land 0x9008001041248008041008200 (rangeMask 24 30)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_30 = true := by rfl

def hp1Cert_p20_24_39 : List CertTree :=
[(P 0x817e7b78766664)]

theorem checkHp1_p20_24_39 : checkKAll (20) (83) 24 39 (Nat.land 0x9008001041248008041008200 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_39 = true := by rfl

def hp1Cert_p20_24_51 : List CertTree :=
[(P 0x78766d6c6a),(P 0x7f7c757372706f6c69676664)]

theorem checkHp1_p20_24_51 : checkKAll (20) (95) 24 51 (Nat.land 0x9008001041248008041008200 (rangeMask 24 51)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_51 = true := by rfl

def hp1Cert_p20_24_54 : List CertTree :=
[(B 0x94817c787670696664605e5a5855 39 D (X 0x635d (LeafCert.neither [11] [(39,[(-15,1)])] [39] [[(11,-1),(17,-1),(21,1),(35,1),(39,2),(57,-1),(59,1),(65,1),(71,-1),(77,1),(87,-1)]] 0 1 [(-15,1)]))),(B 0x8882817c76736d6a64615b5855514f4e49 30 (B 0x78755a 39 (P 0x63605d57) (P 0x66605d57)) (P 0x6966574b))]

theorem checkHp1_p20_24_54 : checkKAll (20) (98) 24 54 (Nat.land 0x9008001041248008041008200 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_54 = true := by rfl

def hp1Cert_p20_24_57 : List CertTree :=
[(P 0x817e7c7b7876736a69676664615e5b5a55514f4e),(P 0x7397766d6c67605e5755),(B 0x827e9a937f7c7b7876706d69665e5b5a55514f4e 39 (P 0x60) (P 0x5d)),(B 0x76736a6764615e5855 30 (B 0x82815a 51 (P 0x635754) (P 0x6966)) (P 0x9a7b5a))]

theorem checkHp1_p20_24_57 : checkKAll (20) (101) 24 57 (Nat.land 0x9008001041248008041008200 (rangeMask 24 57)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_57 = true := by rfl

def hp1Cert_p20_24_60 : List CertTree :=
[(B 0x8276706a645e5b5a58 39 (P 0x88817f7c73) (P 0x7b726f6c5d)),(B 0x7f7e76706f6a64605e 30 (P 0x726c) (P 0x63)),(B 0xa26f6d605b5a58 30 (P 0x7e78766a6966) (P 0x827f7e7c66)),(B 0x8b7c76706a645e5b5a58 39 (P 0x6c635d) (P 0x786f6c66635d)),(B 0x6760 39 (P 0x73a29776706d6c) (B 0x73726f6c 54 (P 0x827f6a64) (P 0x7f6aa2827c)))]

theorem checkHp1_p20_24_60 : checkKAll (20) (104) 24 60 (Nat.land 0x9008001041248008041008200 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_60 = true := by rfl

def hp1Cert_p20_24_66 : List CertTree :=
[(B 0x70645e5b58554c4946 57 (P 0x9a9794918e8b8882817f766d6a67) (B 0x45 51 (P 0xa09d8e8b8882817f766d6a) (B 0xb57f69 54 (B 0x766c604e48 39 D (P 0x7866ac7e7257)) (P 0x9c78726c66605a544e48)))),(P 0x8882817573726d6c6664635e5d585755),(P 0x88827f7673726d6c6664635e5d585755),(B 0x615e5855514c49 30 (B 0x82644e 39 (P 0x8e8b817f7e76706a) (P 0x7e7b75ac9c96947c766c)) (P 0x827f7c767370645d5a4e)),(B 0xa867554c4946 30 (P 0x9794918e8b8882817f76736d6a645b) (B 0x6a5b4e 51 (P 0x9794918b8882817f7876736d64) (B 0x7f7869 39 (P 0x706f6d645a574b) (B 0xb582756f6d6457 54 (P 0x605d5448) (K 0x735d5448))))),(B 0x70645e5b58554c4946 57 (P 0x9a9794918e8b8882817f76736d6a67) (B 0x45 51 (B 0x9d8e8b82817f7e76736d6a 39 (P 0x514b) (P 0x6f574b)) (B 0x7f69 54 (B 0x81b2a69c9a917c7666514e48 39 (P 0x4b) (K 0)) (P 0xa678766c6a665a514e48))))]

theorem checkHp1_p20_24_66 : checkKAll (20) (110) 24 66 (Nat.land 0x9008001041248008041008200 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_66 = true := by rfl

def t_p20_24_72_0 : CertTree := (B 0x5e5b58554f4c4645 51 (B 0x7e9d82817b7673706a6764 54 (B 0x54 57 (B 0 39 (P 0x5d) (P 0x4b)) (P 0x51)) (P 0x6654)) (B 0x69 60 (B 0xa29f78705a48 54 (P 0x90827c66) (P 0x7e767260)) (B 0x70 54 (B 0xb266 57 (P 0x817e7b78766a6451) (B 0x7b76b8a29c82605a51 39 (P 0x4b) (X 0 LeafCert.inExtraK0))) (P 0xa27c78726c6a664e))))
theorem ct_p20_24_72_0 : checkOneKTree (20) (116) 24 72 0x1041248008041000000 0x1000000000001000000 0x20180c324860a4c808964224800 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_24_72_0 = true := by rfl
def t_p20_24_72_1 : CertTree := (B 0x4f 54 (B 0x6d58 30 (P 0x817e7b7876736c6a645e55) (P 0xa294827876756c66605d5a5554)) (B 0x6c675e5d584e 30 (P 0x706d5554) (P 0x9c9794939190827b6d5554)))
theorem ct_p20_24_72_1 : checkOneKTree (20) (116) 24 72 0x1041248008041000000 0x1000000000001000000 0x20180c324860a4c808964224800 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_24_72_1 = true := by rfl
def t_p20_24_72_2 : CertTree := (B 0x6c58 30 (B 0x938b7f78706d69666154 39 (P 0x6a63) (P 0x60)) (P 0x736d6a696461605754))
theorem ct_p20_24_72_2 : checkOneKTree (20) (116) 24 72 0x1041248008041000000 0x1000000000001000000 0x20180c324860a4c808964224800 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_72_2 = true := by rfl
def t_p20_24_72_3 : CertTree := (B 0x4f 39 (P 0x6c64615d58) (B 0x60 30 (B 0xa09a7b7055 51 (P 0x5b51) (X 0 (LeafCert.neitherK0 [(81,[(-33,1),(-27,-2),(-21,1),(-1,1),(3,1),(5,-1)]),(77,[(-33,-3),(-27,2),(-21,-3),(-15,1),(-7,-1),(-1,-1)]),(71,[(-33,-1),(-21,-1),(-15,1)]),(65,[(-7,1),(-3,1)]),(51,[(-27,-1),(-15,1)]),(39,[(-27,1)]),(21,[(-21,-1)]),(57,[(-7,1),(3,1)]),(11,[(-7,-1)])]))) (B 0x93769a94827c665e5a5554 51 (P 0x5b) (K 0x756461))))
theorem ct_p20_24_72_3 : checkOneKTree (20) (116) 24 72 0x1041248008041000000 0x1000000000001000000 0x20180c324860a4c808964224800 54 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_72_3 = true := by rfl
def t_p20_24_72_4 : CertTree := (B 0x4f 54 (B 0x6c58 30 (P 0x8b817e7c7876736a645e55) (B 0xb89c827c7b5e5554 51 (P 0x66645751) (P 0x6f666051))) (B 0x6c675e5d584e 30 (P 0x6d6463605a5554) (P 0x96949382817b75605a5554)))
theorem ct_p20_24_72_4 : checkOneKTree (20) (116) 24 72 0x1041248008041000000 0x1000000000001000000 0x20180c324860a4c808964224800 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_72_4 = true := by rfl
def t_p20_24_72_5 : CertTree := (B 0x60 39 (B 0x7b6c67 54 D (B 0x6d 57 D (P 0x5e))) (B 0 57 (B 0x7b6c675e 30 D (P 0xa37370)) (B 0x7b6763 51 (P 0x9c78766f6d64) (B 0x6f 30 (B 0 54 (P 0x7c94908e827e) (P 0x72706c66)) (P 0x907ca29a7870)))))
theorem ct_p20_24_72_5 : checkOneKTree (20) (116) 24 72 0x1041248008041000000 0x1000000000001000000 0x20180c324860a4c808964224800 60 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_72_5 = true := by rfl
def t_p20_24_72_6 : CertTree := (B 0x5e5b58554f4c4645 51 (B 0x9d82817b7673706a6764 54 (P 0x6c6654) (P 0x665a54)) (B 0x69 60 (B 0x7057 57 (P 0x635a51) (B 0 39 (P 0x7b787675736f67644b) (B 0x674b 54 (X 0x9a766a4e (LeafCert.neitherK0 [(81,[(-37,-1),(-31,1)]),(65,[(-37,1),(-21,-1),(-19,-1)]),(35,[(-37,4),(-25,-3),(-21,-3),(-7,-1)]),(11,[(-37,-2),(-25,1),(-21,1)]),(39,[(-37,1),(-25,-1)]),(29,[(-37,1)])])) (K 0xa27e7c78726c6a665a)))) (B 0x7066645a48 54 (P 0x7c766c60) (B 0x786c6a 39 D (B 0x6d 57 D (K 0))))))
theorem ct_p20_24_72_6 : checkOneKTree (20) (116) 24 72 0x1041248008041000000 0x1000000000001000000 0x20180c324860a4c808964224800 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_72_6 = true := by rfl
def hp1Cert_p20_24_72 : List CertTree := [t_p20_24_72_0,t_p20_24_72_1,t_p20_24_72_2,t_p20_24_72_3,t_p20_24_72_4,t_p20_24_72_5,t_p20_24_72_6]

theorem checkHp1_p20_24_72 : checkKAll (20) (116) 24 72 (Nat.land 0x9008001041248008041008200 (rangeMask 24 72)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_72 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 24 72)) = 0x1041248008041000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) = 0x1000000000001000000 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (20))))) = 0x20180c324860a4c808964224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_24_72
  refine checkKAll_of_dirs (cs1 := [t_p20_24_72_2,t_p20_24_72_3,t_p20_24_72_4,t_p20_24_72_5,t_p20_24_72_6]) (aBits := [30,39]) (bBits := [51,54,57,60,66]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_24_72_0 ?_; refine checkKDirList_cons_tree ct_p20_24_72_1 ?_; rfl
  · refine checkKDirList_cons_tree ct_p20_24_72_2 ?_; refine checkKDirList_cons_tree ct_p20_24_72_3 ?_; refine checkKDirList_cons_tree ct_p20_24_72_4 ?_; refine checkKDirList_cons_tree ct_p20_24_72_5 ?_; refine checkKDirList_cons_tree ct_p20_24_72_6 ?_; rfl

def t_p20_24_87_0 : CertTree := (B 0xab614f494645 39 (B 0x5e5855 72 (B 0x78a27b69544b 54 D (P 0x63)) (B 0x67544b 54 (P 0x938b82a2947c) (B 0xa29a947c7b 66 (P 0x51) (P 0x6a)))) (B 0 72 (B 0x675e5855544b 57 (P 0x73706a64) (P 0xa3a29d9a7b)) (B 0x6958544b 66 (B 0x645e5551 51 (P 0x66) (P 0x9a947f75)) (P 0x7b706a64b175726c5e51))))
theorem ct_p20_24_87_0 : checkOneKTree (20) (131) 24 87 0x8001041248008041000000 0x8000000000000001000000 0x304201904325860a4c808964224000 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_24_87_0 = true := by rfl
def t_p20_24_87_1 : CertTree := (B 0x5e4f49464240 66 (B 0x67645b58554c 60 (B 0xc1ac9a7e7673706a 51 (B 0 54 (P 0x60) (B 0 57 (P 0x4e) (K 0))) (P 0x4b)) (B 0x6c 51 (P 0x5a574b) (P 0x7573706a695a4b))) (B 0x45 51 (B 0xaeaba2706a6761 60 (P 0x6f5d5a4b) (P 0x605d574b)) (B 0 60 (P 0x64605d5b585755524b) (B 0x7e6c6a5b4b 57 (B 0x6f5d 54 (X 0xb176 (LeafCert.neitherK0 [(81,[(-22,1),(-21,1),(-7,-1),(-6,1),(8,-1),(9,-2)]),(66,[(-22,-1),(-7,-1),(9,-1)]),(65,[(-22,1)]),(50,[(-7,1)]),(35,[(-37,-1)]),(51,[(-21,-1)])])) (P 0x7573726658)) (B 0xb1ae6f67 54 (P 0x75737266) (P 0x82817572))))))
theorem ct_p20_24_87_1 : checkOneKTree (20) (131) 24 87 0x8001041248008041000000 0x8000000000000001000000 0x304201904325860a4c808964224000 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_24_87_1 = true := by rfl
def t_p20_24_87_2 : CertTree := (P 0x72a3978275665e5d5a)
theorem ct_p20_24_87_2 : checkOneKTree (20) (131) 24 87 0x8001041248008041000000 0x8000000000000001000000 0x304201904325860a4c808964224000 54 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) false t_p20_24_87_2 = true := by rfl
def t_p20_24_87_3 : CertTree := (P 0x72a3978275665e5d5a)
theorem ct_p20_24_87_3 : checkOneKTree (20) (131) 24 87 0x8001041248008041000000 0x8000000000000001000000 0x304201904325860a4c808964224000 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_87_3 = true := by rfl
def t_p20_24_87_4 : CertTree := (B 0x55c05e5b4c49 39 (P 0x827e7673706d6a6458) (B 0x58 51 (P 0x827f7673706d6a64) (B 0 60 (P 0x646357544b) (B 0x82706d696454 54 (B 0x947f7c 57 (P 0x6a5d5a) (P 0x635a)) (B 0 57 (P 0x67635a) (P 0x7673726a5d5a))))))
theorem ct_p20_24_87_4 : checkOneKTree (20) (131) 24 87 0x8001041248008041000000 0x8000000000000001000000 0x304201904325860a4c808964224000 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_87_4 = true := by rfl
def t_p20_24_87_5 : CertTree := (B 0x5e4f49464240 66 (B 0x67645b58554c 57 (P 0xa99a93907e7b6a) (B 0x9c7b 54 (P 0x5ab5765d) (P 0x5a4e))) (B 0x45 51 (B 0xaeab706a676461 60 (P 0x6f5d5a4b) (P 0x605d574b)) (B 0 60 (P 0x64605d5b585755524b) (B 0x7e6c6a5b4b 57 (B 0x6f51 54 (X 0x7655 (LeafCert.neitherK0 [(81,[(-37,-1),(-7,1),(-6,-1),(-4,-1),(9,1)]),(66,[(-22,-1),(-7,1)]),(65,[(-22,1),(-6,1)]),(50,[(-22,1)]),(35,[(-37,1)]),(51,[(-21,1)])])) (P 0x7573726658)) (B 0x6f67 54 (P 0x7573726655) (P 0x82817572554e))))))
theorem ct_p20_24_87_5 : checkOneKTree (20) (131) 24 87 0x8001041248008041000000 0x8000000000000001000000 0x304201904325860a4c808964224000 72 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) true t_p20_24_87_5 = true := by rfl
def hp1Cert_p20_24_87 : List CertTree := [t_p20_24_87_0,t_p20_24_87_1,t_p20_24_87_2,t_p20_24_87_3,t_p20_24_87_4,t_p20_24_87_5]

theorem checkHp1_p20_24_87 : checkKAll (20) (131) 24 87 (Nat.land 0x9008001041248008041008200 (rangeMask 24 87)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_87 = true := by
  have hPc : (Nat.land 0x9008001041248008041008200 (rangeMask 24 87)) = 0x8001041248008041000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) = 0x8000000000000001000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (20))))) = 0x304201904325860a4c808964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p20_24_87
  refine checkKAll_of_dirs (cs1 := [t_p20_24_87_3,t_p20_24_87_4,t_p20_24_87_5]) (aBits := [30,39,51,54]) (bBits := [57,60,66,72]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p20_24_87_0 ?_; refine checkKDirList_cons_tree ct_p20_24_87_1 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p20_24_87_2 ?_; rfl
  · refine checkKDirList_cons_tree ct_p20_24_87_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p20_24_87_4 ?_; refine checkKDirList_cons_tree ct_p20_24_87_5 ?_; rfl

def hp1Cert_p20_24_96 : List CertTree :=
[(B 0xab696661605a 51 (P 0x6f6a) (P 0x756a)),(B 0x4e4c4b4948 57 (P 0x70615e5d5b58) (B 0x5e5d58 54 (B 0x7c7b 66 (P 0x7f73725a55) (P 0x70665a55)) (P 0x78726f63b2aca69d9a75))),(B 0x6c696664635d5a57544e4b 57 (P 0x5e) (P 0x756f6a4f)),(P 0x76726d6c696664615a544e),(P 0x7e7c75706f69645e5d54),(P 0x6a696664615a544e),(B 0x4e4b48 57 (P 0x908e87817b756c6963605d) (B 0x7b67635e 60 (P 0x9c9a73ae60) (B 0xae60 51 (P 0x645a5752) (P 0x6f6c6a696452)))),(B 0x6966605d5a544b4845403c39 39 (P 0x3d) (B 0x63 72 (P 0x817e7b78726f6c46) (B 0x6c46 57 (B 0x75 51 (P 0x9f977c7670) (P 0x7058bab76f49)) (B 0x754f 54 (P 0x7f7e7673) (B 0 51 (B 0x7e6a6149 60 (P 0x52) (P 0x52)) (P 0x766a645549))))))]

theorem checkHp1_p20_24_96 : checkKAll (20) (140) 24 96 (Nat.land 0x9008001041248008041008200 (rangeMask 24 96)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_96 = true := by rfl

def hp1Cert_p20_24_99 : List CertTree :=
[(B 0x614c4946453d3a3937 39 (B 0x72665e5d57543f 54 (P 0x9a7b67) (P 0x7b6c67)) (B 0x58 87 (B 0x5b3c 54 (P 0x6766635e5d5754514e) (B 0x6763 60 (P 0x6d5e5d57544f) (P 0x6ca9a8a097917c69))) (B 0xb75b553c 51 (P 0x7b786d6a67645e) (B 0 72 (P 0x7b706d6a67645e4b) (B 0xa869644b 57 (P 0x60) (P 0x9a75)))))),(B 0x5e5d5b5755 54 (P 0x67ae7b7663) (B 0xae7267 60 (P 0x69) (B 0x6c 51 D (B 0 57 D (B 0 66 (P 0x66) (B 0 72 D (K 0))))))),(P 0xa967635e58554f),(P 0x5a5855),(P 0x675d5b5857),(P 0x5a5855),(B 0x5b554f4c494846453d 39 (P 0x66635e5d573f) (B 0x5e58 60 (P 0x60a969676454) (B 0x6954 54 (P 0x665d574e) (B 0x7863 57 (P 0x7f765d) (P 0x7b725d))))),(B 0x524c4948463d3a393734 54 (P 0x88817f736d6a6764615e5b58554f) (B 0 51 (B 0x766d5b58554f 30 (P 0x756a6967645e) (B 0x5e36 66 (P 0x69676664) (P 0x6966))) (B 0 72 (B 0x765b58554f4e 30 (P 0x6d6a6764615e) (P 0x736d5e36)) (B 0x4e 30 (B 0x61 87 (P 0x6c5bb17863575451ca66604542) (B 0xab69666055423c 39 (P 0x6f6457543f) (P 0x75706f67645e))) (B 0x615b4f36 87 (P 0x6663605d57555451423c) (B 0x6455453c 39 (P 0x605e5d543f) (P 0xa07e6c675e58)))))))]

theorem checkHp1_p20_24_99 : checkKAll (20) (143) 24 99 (Nat.land 0x9008001041248008041008200 (rangeMask 24 99)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_24_99 = true := by rfl

def hp0Cert_p20_24 : List (List CertTree) := [hp1Cert_p20_24_30,hp1Cert_p20_24_39,hp1Cert_p20_24_51,hp1Cert_p20_24_54,hp1Cert_p20_24_57,hp1Cert_p20_24_60,hp1Cert_p20_24_66,hp1Cert_p20_24_72,hp1Cert_p20_24_87,hp1Cert_p20_24_96,hp1Cert_p20_24_99]

theorem checkHp0_p20_24 : checkHp0Cert (20) 0x9008001041248008041008200 24 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [30,39,51,54,57,60,66,72,87,96,99] hp0Cert_p20_24 = true := by
  unfold hp0Cert_p20_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_24_99 ?_
  rfl

def hp1Cert_p20_30_60 : List CertTree :=
[(P 0x7f7e7c7b76757372706f6a646361605e5d5a575554524f4e4c),(K 0x947f7e767573706f6c6a6463615e5d5a575554524f4e4c),(B 0x8a8276706a645e55524f4e4c 51 (B 0x817f7b51 39 (P 0x6f6c696357544b) (P 0x726f6c66635d57)) (P 0xac9d7f78666051)),(B 0x827f73706a67646155524f 54 (P 0xa094918e817e7c7b) (P 0x7b766051))]

theorem checkHp1_p20_30_60 : checkKAll (20) (110) 30 60 (Nat.land 0x9008001041248008041008200 (rangeMask 30 60)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_30_60 = true := by rfl

def hp1Cert_p20_30_66 : List CertTree :=
[(B 0x64615e524f4c 54 (B 0x82 51 (B 0x789488817f7c7b7670 57 (P 0x5a51) (P 0x5a51)) (B 0x6957 57 (P 0x88817f7c7b706a51) (B 0x7f6651 39 (P 0x6c6a63605d544b) (X 0x4b LeafCert.inExtraK0)))) (B 0x967699826a66604e 51 (P 0x817869) (B 0x7f7269 39 D (B 0 57 (P 0x5d) (K 0)))))]

theorem checkHp1_p20_30_66 : checkKAll (20) (116) 30 66 (Nat.land 0x9008001041248008041008200 (rangeMask 30 66)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_30_66 = true := by rfl

def hp1Cert_p20_30_72 : List CertTree :=
[(B 0x7b736d6a6764615e5b554c4640 60 (B 0x759d9488827f7c7876 51 (P 0x6c574b) (B 0x6c4b 54 (P 0x48) (B 0 57 (P 0x45) (X 0 LeafCert.inExtraK0)))) D),(B 0x706a6764615e58554c46 51 (P 0x9a94827f7e7c7b7876734b) (B 0x69574b 54 (P 0xb2a3947e766648) (P 0xa69a937e7c7b7876725a4e))),(B 0x6764615e5b584c46403d 60 (B 0x42 39 (P 0x9d9a97948e88827f7c7b73706d3f) (B 0x3f 54 (P 0x7c605db8b288827b9c96765748) (B 0x9c96827c764e48 57 (P 0x736c635d5445) (P 0x947e7b78756f6c5d)))) D)]

theorem checkHp1_p20_30_72 : checkKAll (20) (122) 30 72 (Nat.land 0x9008001041248008041008200 (rangeMask 30 72)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_30_72 = true := by rfl

def hp1Cert_p20_30_87 : List CertTree :=
[(P 0x69676361544f4e4c),(P 0x6c6963615e5d5a57514e),(P 0xa39c7c736d645e5b5851),(P 0x605e),(P 0xab7f7875726963615e5d5a57514e),(B 0x6aa269615e5b5855 54 (B 0x73635a 60 D D) (P 0x7c7370635a))]

theorem checkHp1_p20_30_87 : checkKAll (20) (137) 30 87 (Nat.land 0x9008001041248008041008200 (rangeMask 30 87)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_30_87 = true := by rfl

def hp1Cert_p20_30_96 : List CertTree :=
[(P 0x66605e5b5a58),(B 0x66615a 57 (P 0x90827c7570) (B 0x7c76706f695b 39 D (B 0 60 (P 0x73) D))),(P 0x696160),(B 0x66615b 54 (P 0x6c6460) (B 0x9c967f7e726d6460 39 D (K 0x55))),(B 0xa36c605e5b5a58 51 D (P 0x6f61))]

theorem checkHp1_p20_30_96 : checkKAll (20) (146) 30 96 (Nat.land 0x9008001041248008041008200 (rangeMask 30 96)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 96)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_30_96 = true := by rfl

def hp1Cert_p20_30_99 : List CertTree :=
[(B 0x55544f4c 87 (P 0x6f6c696663605d5b5a57) (B 0x5b58 54 (P 0x69a99f7b5e5a) (B 0x5a 66 (P 0x63615e) (P 0x907b6761a863)))),(B 0x615e5b5855524f4c 54 (P 0x67645a4e) (B 0x64 72 (P 0x7f7b9182) (B 0 57 (P 0x76756c6751) (B 0x766751 60 (P 0x605d54) (P 0x7c73726a54))))),(P 0x9a7b6f5a57),(P 0x9d7c7b76756f6c5855),(P 0xa97f7c6964615e5b55),(P 0x817f78706d6664615b5a),(P 0x9693817b766c5855),(B 0x4f4c4945 60 (P 0x786f6c6963605d5a57bbb8b55b54) (B 0x695b 51 (P 0x7673706a6764615e58554b) (B 0x4b 66 (B 0x7f78706d666157 54 D (P 0x554e)) (B 0x66615e57 54 (P 0x6f6d6a635a4e) (P 0x90816f6a5a554e))))),(B 0x696663605d5a5754514845423c 39 (P 0x5e5552) (B 0x6c 87 (P 0x6f5852) (B 0xb775724c49 66 (P 0x61) (P 0x7f61))))]

theorem checkHp1_p20_30_99 : checkKAll (20) (149) 30 99 (Nat.land 0x9008001041248008041008200 (rangeMask 30 99)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 99)) (20))))) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) hp1Cert_p20_30_99 = true := by rfl

def hp0Cert_p20_30 : List (List CertTree) := [hp1Cert_p20_30_60,hp1Cert_p20_30_66,hp1Cert_p20_30_72,hp1Cert_p20_30_87,hp1Cert_p20_30_96,hp1Cert_p20_30_99]

theorem checkHp0_p20_30 : checkHp0Cert (20) 0x9008001041248008041008200 30 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [39,51,54,57,60,66,72,87,96,99] hp0Cert_p20_30 = true := by
  unfold hp0Cert_p20_30
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_30_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_30_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_30_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_30_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_30_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p20_30_99 ?_
  rfl

def hp0Cert_p20_39 : List (List CertTree) :=
[[(P 0x7f7c78767573726f6a69676663605e5d5b5a585755514e49),(P 0x8e8882817f7b7673706d67),(B 0x8882817f7673706d6a5e5b5855524946 54 (B 0x9a9794918e7b 51 (P 0x544ebbafa36648) (P 0x5a5754514e48)) (P 0x786c635145))],[(B 0x706d6a675b 57 (B 0x8e8882817f76735d 54 (B 0 51 (P 0x60) (X 0 LeafCert.inExtraK0)) (P 0x66)) (B 0x736c5d 51 (P 0x918e827f7e) (P 0x9d977f7e78)))],[(B 0x9381766d6a67645e5855514f 51 (P 0x82756f6c66605d5a54) D),(B 0x9381766d6a67645e5855514f 51 (P 0x8275726c6966605a54) D),(B 0x7f786d6a6967645e5755524f 54 (P 0xb2949182817e735a) (P 0x817eb2755a)),(B 0x709c7b6d67645554 60 (B 0 51 (P 0x7e736957) (B 0x73 54 (P 0xa09d9a82817e78) (B 0x9d7e8e82817c 57 (P 0x635a) (P 0x5d5a)))) D)],[(B 0x706f6c57554c 54 D (B 0 72 D (P 0x7267))),(B 0x6d6c605e5b58554f 57 (P 0x6766) (P 0x767567)),(P 0x6c5d585552),(B 0x7f706f6d6c695e5b5a58 54 (P 0x6463) (P 0x6a676463)),(B 0x7b6d605e5b58554f 57 (P 0xa0948281767567) (P 0x76756751))],[(P 0x73706d6a6764615e5b),(P 0x706d6a64615e),(P 0x6d6a6761)],[(P 0x66),(P 0x817b766d6766635d),(P 0x6c6360),(P 0x66),(P 0x66),(P 0x66),(P 0x6a67666461524f)]]

theorem checkHp0_p20_39 : checkHp0Cert (20) 0x9008001041248008041008200 39 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [51,54,57,60,66,72,87,96,99] hp0Cert_p20_39 = true := by rfl

def hp0Cert_p20_51 : List (List CertTree) :=
[[(P 0x9d978e82817f7b767573726c6a67666463615e5d5b5a5751),(X 0xafa99d97948e82817f7b7675736c6a67666463615b5a585552 LeafCert.inExtraK0)],[(B 0x827f737064615e 60 (B 0x918e817e 57 (P 0x69666360) (P 0x5d)) D),(K 0x7e78767372706a6966646361605e5d5b5a5754)],[(B 0x94918e8882817f7673706d6a615855524f 60 (B 0 66 (B 0x54 57 (P 0x635d5751) (P 0x605d5751)) (B 0x5754 57 (P 0x5a51) (P 0x605d51))) D),(P 0x5a585552),(B 0x766a676160585755 57 (P 0x75726f6c5a) (K 0x9a7f7e7c7b78726f635d)),(P 0x9d9a978e8882817f767573706a6763615a585552)],[(B 0x7b726f63605d5754514e 57 (P 0x969082817e78) (P 0x4f)),(P 0x7872706f6c),(B 0x817c6f6c63605d5b5754 72 (P 0x736a6764) (B 0x786a 66 (P 0x5e58) (P 0x7f7e6d58)))],[(P 0x7c7b7875726f6c69665a57),(B 0x66645b5755 72 (P 0x676360) (B 0x9c9781767363 66 (K 0x695a) (K 0x695a))),(B 0x6664 60 (P 0x78706f6c69) D)],[(P 0x82817e7875726f6c9d7c66605d57),(B 0x7c695e57 72 (P 0x726d6a6761) (B 0xa676 54 D (B 0x726761 87 D (B 0x6a58 66 (P 0x5b) (P 0x7364))))),(P 0x706f6d67),(P 0x7b7567),(B 0x605e 72 (B 0x9a7b756761 54 D (P 0x6463)) (P 0x66a3978e7b706c6461))]]

theorem checkHp0_p20_51 : checkHp0Cert (20) 0x9008001041248008041008200 51 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [54,57,60,66,72,87,96,99] hp0Cert_p20_51 = true := by rfl

def hp0Cert_p20_54 : List (List CertTree) :=
[[],[(B 0x9f979388827f7c7b76756663615d5a58575451 60 (P 0x6c5b52) D)],[(B 0x94918882817c7b76736d67645b585552 66 (P 0x57) (B 0x6663 60 (P 0x6c5d5a) D)),(P 0x827e7c7673706d6c67666463605e5d5a5855)],[(B 0x7c67645855 72 (P 0x94918882817b76736d) (B 0x82817b76755d 60 (P 0x726d6054) D)),(B 0x7b6d5b55 66 (P 0x76736f6664615a) (P 0x76739f9c817c706f5a))],[(B 0x75605a54 87 (P 0x6f6d66635b55) (B 0x6d615b55 72 (B 0x6c5e 66 (X 0x66 (LeafCert.neitherK0 [(95,[(-21,-1),(-9,2),(-3,-2)]),(81,[(-9,2),(-7,-1),(-3,-4)]),(51,[(-9,1),(-3,-1)]),(65,[(-9,-1)])])) (P 0x706a666458)) (P 0xa07c76726c645e)))],[(B 0x7b726d6c69635e5d5a57 87 (P 0x827564) (P 0x7664))]]

theorem checkHp0_p20_54 : checkHp0Cert (20) 0x9008001041248008041008200 54 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [57,60,66,72,87,96,99] hp0Cert_p20_54 = true := by rfl

def hp0Cert_p20_57 : List (List CertTree) :=
[[],[(X 0x82817f7c787572706f6d6c6a6766635e5d5b5a585755 LeafCert.inExtraK0)],[(B 0x9f94817c7b767554 66 (P 0x6c6a66646361605d5857) (P 0x7e7873706f6c6a696664635e5b55))],[(P 0x948e82817f7c73706d6a67645d5b5855)],[],[(P 0x7e78756f9d9a7c6d605e5d),(B 0x7f6f67 60 D (P 0x6d6a)),(P 0x7b7673706d66),(P 0x7f7e7c7372706766645e),(P 0x7f7875726d6c6663605e5d)]]

theorem checkHp0_p20_57 : checkHp0Cert (20) 0x9008001041248008041008200 57 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [60,66,72,87,96,99] hp0Cert_p20_57 = true := by rfl

def hp0Cert_p20_60 : List (List CertTree) :=
[[],[],[(P 0x90817f7c73706f6d6c6963605d),(P 0x726f6c6a6967646361)],[(B 0x7f7c706d6a66615e5b 72 (P 0x726c60) (B 0x7260 87 D (K 0))),(X 0x827876706f6c676663 (LeafCert.neither [57] [(71,[(-25,1)])] [71] [[(57,-1),(59,1),(71,2),(81,2),(105,1),(107,1),(117,1),(119,-1)]] 0 1 [(-25,2)])),(P 0x75736f6d6966646361605d)],[(P 0x736d),(P 0x736d),(P 0x7c73706d6a67)]]

theorem checkHp0_p20_60 : checkHp0Cert (20) 0x9008001041248008041008200 60 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [66,72,87,96,99] hp0Cert_p20_60 = true := by rfl

def hp0Cert_p20_66 : List (List CertTree) :=
[[(P 0x73)]]

theorem checkHp0_p20_66 : checkHp0Cert (20) 0x9008001041248008041008200 66 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [72,87,96,99] hp0Cert_p20_66 = true := by rfl

def hp0Cert_p20_72 : List (List CertTree) :=
[[(P 0x6f),(P 0x7f756f6d6c696766)]]

theorem checkHp0_p20_72 : checkHp0Cert (20) 0x9008001041248008041008200 72 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [87,96,99] hp0Cert_p20_72 = true := by rfl

def hp0Cert_p20_87 : List (List CertTree) :=
[[]]

theorem checkHp0_p20_87 : checkHp0Cert (20) 0x9008001041248008041008200 87 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [96,99] hp0Cert_p20_87 = true := by rfl

def hp0Cert_p20_96 : List (List CertTree) :=
[[]]

theorem checkHp0_p20_96 : checkHp0Cert (20) 0x9008001041248008041008200 96 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [99] hp0Cert_p20_96 = true := by rfl

def hp0Cert_p20_99 : List (List CertTree) :=
[]

theorem checkHp0_p20_99 : checkHp0Cert (20) 0x9008001041248008041008200 99 (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) [] hp0Cert_p20_99 = true := by rfl

def treeCert_p20 : List (List (List CertTree)) := [hp0Cert_p20_9,hp0Cert_p20_15,hp0Cert_p20_24,hp0Cert_p20_30,hp0Cert_p20_39,hp0Cert_p20_51,hp0Cert_p20_54,hp0Cert_p20_57,hp0Cert_p20_60,hp0Cert_p20_66,hp0Cert_p20_72,hp0Cert_p20_87,hp0Cert_p20_96,hp0Cert_p20_99]

theorem checkTree_p20 : checkForSCert (20) (inExtraK0 (20)) (inExtra (20)) (inLoss (20)) treeCert_p20 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(20 : Int))) = 0x9008001041248008041008200 := by rfl
  have hA : (Nat.land 0x9008001041248008041008200 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x9008001041248008041008200 = [9,15,24,30,39,51,54,57,60,66,72,87,96,99] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p20
  refine checkForSCertLoop_cons checkHp0_p20_9 ?_
  refine checkForSCertLoop_cons checkHp0_p20_15 ?_
  refine checkForSCertLoop_cons checkHp0_p20_24 ?_
  refine checkForSCertLoop_cons checkHp0_p20_30 ?_
  refine checkForSCertLoop_cons checkHp0_p20_39 ?_
  refine checkForSCertLoop_cons checkHp0_p20_51 ?_
  refine checkForSCertLoop_cons checkHp0_p20_54 ?_
  refine checkForSCertLoop_cons checkHp0_p20_57 ?_
  refine checkForSCertLoop_cons checkHp0_p20_60 ?_
  refine checkForSCertLoop_cons checkHp0_p20_66 ?_
  refine checkForSCertLoop_cons checkHp0_p20_72 ?_
  refine checkForSCertLoop_cons checkHp0_p20_87 ?_
  refine checkForSCertLoop_cons checkHp0_p20_96 ?_
  refine checkForSCertLoop_cons checkHp0_p20_99 ?_
  rfl

end Gk04
