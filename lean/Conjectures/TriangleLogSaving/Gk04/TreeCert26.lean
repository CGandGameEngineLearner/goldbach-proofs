import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p5_0_30 : List CertTree :=
[]

theorem checkHp1_p5_0_30 : checkKAll (5) (35) 0 30 (Nat.land 0x240008201041040048041200201 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_30 = true := by rfl

def hp1Cert_p5_0_39 : List CertTree :=
[]

theorem checkHp1_p5_0_39 : checkKAll (5) (44) 0 39 (Nat.land 0x240008201041040048041200201 (rangeMask 0 39)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_39 = true := by rfl

def hp1Cert_p5_0_42 : List CertTree :=
[]

theorem checkHp1_p5_0_42 : checkKAll (5) (47) 0 42 (Nat.land 0x240008201041040048041200201 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_42 = true := by rfl

def hp1Cert_p5_0_54 : List CertTree :=
[(P 0x726d6964615e5b5857524f),(P 0x63605e),(P 0x63605e),(P 0x6d64605e5b58),(B 0x6d64615e5b585752 39 (B 0x54 21 (P 0x5a) (B 0 24 D (B 0 30 D (P 0x5d)))) (P 0x7054))]

theorem checkHp1_p5_0_54 : checkKAll (5) (59) 0 54 (Nat.land 0x240008201041040048041200201 (rangeMask 0 54)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_54 = true := by rfl

def hp1Cert_p5_0_60 : List CertTree :=
[(B 0x5d 42 (B 0x6964 24 (P 0x6a) (P 0x7b76)) (P 0x6964)),(P 0x5e),(P 0x5e),(P 0x615e5b),(P 0x5e)]

theorem checkHp1_p5_0_60 : checkKAll (5) (65) 0 60 (Nat.land 0x240008201041040048041200201 (rangeMask 0 60)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_60 = true := by rfl

def hp1Cert_p5_0_66 : List CertTree :=
[(B 0x5a575552 39 (P 0x6763) (B 0x67 30 (P 0x6461) (B 0x6a 42 (B 0x69 21 D (B 0 24 (P 0x60) (B 0 54 D (X 0 LeafCert.inExtraK0)))) (P 0x6d69)))),(P 0x5b),(P 0x645b5857555452),(B 0xa05e524f4c 9 (P 0x605d5a5554) (B 0x5b55544e 30 (P 0x7069) (P 0x7069)))]

theorem checkHp1_p5_0_66 : checkKAll (5) (71) 0 66 (Nat.land 0x240008201041040048041200201 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_66 = true := by rfl

def hp1Cert_p5_0_72 : List CertTree :=
[(B 0x5e58524f4c4b46 54 (P 0x6d6a61) (B 0x614e 60 (B 0x57 21 D (B 0 39 D (P 0x6c))) (P 0x5b57))),(P 0x5e5b5752),(P 0x5b57),(B 0x615e5b57524f 21 (P 0x51) (P 0x60)),(B 0x5e5b5857524f4c4b 24 (B 0x54 21 (P 0x51) (B 0 30 D (B 0 39 (P 0x5d) (B 0 42 D (B 0 54 D (X 0 LeafCert.inExtraK0)))))) (P 0x676154)),(P 0x5e5a585552)]

theorem checkHp1_p5_0_72 : checkKAll (5) (77) 0 72 (Nat.land 0x240008201041040048041200201 (rangeMask 0 72)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 72)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_72 = true := by rfl

def hp1Cert_p5_0_81 : List CertTree :=
[(B 0x54514f4e4b48 21 D (B 0 60 D (P 0x69605a52))),(P 0x5b5a524f4c),(P 0x5b5a524f4c),(B 0xa05e4c48 21 (P 0x615b524f46) (B 0 54 (P 0x5851) (B 0xa861 30 (P 0x877854) (P 0x78)))),(P 0xa863605d5754514e4b48)]

theorem checkHp1_p5_0_81 : checkKAll (5) (86) 0 81 (Nat.land 0x240008201041040048041200201 (rangeMask 0 81)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_81 = true := by rfl

def hp1Cert_p5_0_87 : List CertTree :=
[(B 0x4943403f3d37 72 (P 0x55524f4e4c4b484642) (B 0x3c 21 (P 0x615e5b5552514f4c) (B 0 66 (P 0x5e5b5552514f4c42) (B 0x514c42 24 (P 0x54524f4e4b48) (B 0x4f 60 (P 0x735b57524e4b48) (B 0xb25b52 30 (P 0x554b) (P 0x9693694b))))))),(P 0x5e5b5855524f4c4943),(P 0xa6a35b4f49),(P 0x7055524f),(P 0x524f),(B 0x78524f49 54 D (P 0x58554e)),(P 0x5e5b5855524f4c4943),(P 0x645e5b5855524f4c494643403f3d),(B 0x494843423f 21 (P 0x55524f4c) (B 0 60 (P 0x5855524f4c) (B 0x52 66 (P 0x554f4c) (B 0x574c 54 (P 0x5b584b45) (B 0xb2ac6058 30 (P 0x5b) (P 0x635b))))))]

theorem checkHp1_p5_0_87 : checkKAll (5) (92) 0 87 (Nat.land 0x240008201041040048041200201 (rangeMask 0 87)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_87 = true := by rfl

def t_p5_0_102_0 : CertTree := (B 0x433a34302e2827221f 21 (B 0x524c3d3731 87 (P 0x6d5e554f49464024) (B 0x24 30 (B 0x5e5b554f4946 54 (P 0xc17b724b) (P 0x7b724b)) (B 0 66 (P 0xa06942ca5539) (B 0x5542 81 (B 0xae615e5b5746 54 (P 0x4b45) (P 0x6f6445)) (P 0x5e5b574b46332d2a))))) (B 0 81 (B 0x524c463d3733312a 87 (P 0x403f3c) (B 0x4b2d 24 (P 0x3f3c) (P 0x5e554f493f36))) (B 0x3d 66 (B 0x42c439 54 (B 0x615e 87 (P 0x524c463c37) (B 0x552d 42 (P 0x5a57514c3f) (P 0x5a585751))) (P 0x4c4bc1b8b2aea69d615e)) (B 0x4c 87 (B 0x3724 72 (B 0x493631 30 (P 0x5e5b5552464233) (B 0x464233 42 (P 0x5a4e4b3f3c) (P 0x9f6d5a))) (B 0x42 30 (B 0x55463631 39 (P 0x736d5b4f49) (B 0x3c 24 (B 0x4f492d 54 (P 0x6c5d5b58) (P 0x635d4b)) (P 0x66645b524f4940))) (B 0x554633 42 (P 0xb7a9a55a483f3c) (P 0x4ebbb8b7a6a55e5a)))) (B 0x55423724 24 (B 0xc65e52494640 54 (P 0xcab2a97b6d5b) (B 0x7b4e45 39 (P 0x6c645b) (P 0x6f6c))) (B 0x492d 54 (B 0x615e 39 (P 0xb1ac8b7b6d5b5831) (B 0x67 72 (P 0x755452463c3631) (P 0xc1b8b1a59a7364584e))) (B 0xb873a9615e 39 (P 0x6c6736) (B 0 30 (P 0x524f36) (B 0 72 (P 0x4f4b4636) (B 0x46 42 (B 0x8a857b76 60 (P 0x64) (P 0x52)) (B 0 60 (X 0x5b5752 LeafCert.inExtraK0) (P 0x605b5752))))))))))))
theorem ct_p5_0_102_0 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 9 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_0_102_0 = true := by rfl
def t_p5_0_102_1 : CertTree := (B 0xaf5e4c4b46433f3d3a3734 54 (P 0x6661) (B 0x61 24 (P 0x49) (B 0 30 D (B 0 39 (P 0x58) (B 0 42 (B 0 60 (P 0x60) (P 0x5b)) (P 0x75))))))
theorem ct_p5_0_102_1 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 21 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_0_102_1 = true := by rfl
def t_p5_0_102_2 : CertTree := (B 0x52ba4c4943403a3734312e 66 (P 0xb5b17867555139) (B 0x4ec15bb199907855 54 (B 0x7b45 21 D (B 0 39 (P 0x3c) (B 0 30 (B 0 72 (B 0 42 (B 0 60 (P 0x57) (P 0x3f)) (B 0 60 (P 0x3f) (X 0 LeafCert.inExtraK0))) (P 0x33)) (B 0 72 (P 0x33) (P 0x4b))))) (P 0x7b6445)))
theorem ct_p5_0_102_2 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 24 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_0_102_2 = true := by rfl
def t_p5_0_102_3 : CertTree := (B 0x6d554946433a373634 54 (P 0x5e5b584e) (B 0x635e4b 21 D (B 0 39 (P 0x4f) (B 0 42 (B 0 60 (P 0x69) (P 0x52)) (P 0x75)))))
theorem ct_p5_0_102_3 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 30 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_0_102_3 = true := by rfl
def t_p5_0_102_4 : CertTree := (P 0x554c4943)
theorem ct_p5_0_102_4 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 39 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_0_102_4 = true := by rfl
def t_p5_0_102_5 : CertTree := (P 0x514c494843)
theorem ct_p5_0_102_5 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 42 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_0_102_5 = true := by rfl
def t_p5_0_102_6 : CertTree := (P 0x4c)
theorem ct_p5_0_102_6 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 54 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_0_102_6 = true := by rfl
def t_p5_0_102_7 : CertTree := (P 0x514c494843)
theorem ct_p5_0_102_7 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 60 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_0_102_7 = true := by rfl
def t_p5_0_102_8 : CertTree := (B 0xab69ac7855514943 30 (P 0x6663) (P 0x60))
theorem ct_p5_0_102_8 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 66 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_0_102_8 = true := by rfl
def t_p5_0_102_9 : CertTree := (B 0x554946433a373634 54 (P 0x5e584e) (B 0x635e4b 21 D (B 0 39 (P 0x4f) (B 0 42 (B 0 60 (P 0x64) (P 0x52)) (P 0x75)))))
theorem ct_p5_0_102_9 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 72 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_0_102_9 = true := by rfl
def t_p5_0_102_10 : CertTree := (B 0x5e4c4b46433f3d3a3734 66 (P 0xa8615b5542) (B 0x5542 24 (P 0x7849) (B 0x5a4936 30 D (B 0 39 (P 0x58) (B 0 42 (B 0 60 (P 0x5b) (P 0x60)) (P 0x75))))))
theorem ct_p5_0_102_10 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 81 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_0_102_10 = true := by rfl
def t_p5_0_102_11 : CertTree := (B 0x433a373431302e28 66 (B 0xa69c786d5e524f4c4946403d 24 (B 0x36 39 (P 0x45) (P 0x5d)) (P 0x6036)) (B 0 21 (P 0xb56d5e55524f4c4946403d) (B 0x4c 81 (P 0x5e554f4946403f3d332a) (B 0x3d 24 (B 0x4940 30 (B 0x6d5e5b55524f4636 72 D (P 0x634b3c)) (B 0x55 72 (P 0x6a5b524f46423633) (B 0x6a464233 39 (P 0xb28b8a703c36) (B 0x4f3c 54 (P 0x4e453f) (P 0x645b585445))))) (B 0x6a5b494036 39 (P 0x9a998b6d674f) (B 0x4f 54 (P 0x5d58544e45) (B 0xa96d5e 42 (P 0x64b1a261) (B 0 60 (P 0x57555248) (B 0 30 (P 0x64a2695a) (P 0x64b15a55))))))))))
theorem ct_p5_0_102_11 : checkOneKTree (5) (107) 0 102 0x40008201041040048041200201 0x40000000000000000000000001 0x20190c325860a4c908964224804 87 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_0_102_11 = true := by rfl
def hp1Cert_p5_0_102 : List CertTree := [t_p5_0_102_0,t_p5_0_102_1,t_p5_0_102_2,t_p5_0_102_3,t_p5_0_102_4,t_p5_0_102_5,t_p5_0_102_6,t_p5_0_102_7,t_p5_0_102_8,t_p5_0_102_9,t_p5_0_102_10,t_p5_0_102_11]

theorem checkHp1_p5_0_102 : checkKAll (5) (107) 0 102 (Nat.land 0x240008201041040048041200201 (rangeMask 0 102)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_102 = true := by
  have hPc : (Nat.land 0x240008201041040048041200201 (rangeMask 0 102)) = 0x40008201041040048041200201 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) = 0x40000000000000000000000001 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 102)) (5))))) = 0x20190c325860a4c908964224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p5_0_102
  refine checkKAll_of_dirs (cs1 := [t_p5_0_102_6,t_p5_0_102_7,t_p5_0_102_8,t_p5_0_102_9,t_p5_0_102_10,t_p5_0_102_11]) (aBits := [9,21,24,30,39,42]) (bBits := [54,60,66,72,81,87]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p5_0_102_0 ?_; refine checkKDirList_cons_tree ct_p5_0_102_1 ?_; refine checkKDirList_cons_tree ct_p5_0_102_2 ?_; refine checkKDirList_cons_tree ct_p5_0_102_3 ?_; refine checkKDirList_cons_tree ct_p5_0_102_4 ?_; refine checkKDirList_cons_tree ct_p5_0_102_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_p5_0_102_6 ?_; refine checkKDirList_cons_tree ct_p5_0_102_7 ?_; refine checkKDirList_cons_tree ct_p5_0_102_8 ?_; refine checkKDirList_cons_tree ct_p5_0_102_9 ?_; refine checkKDirList_cons_tree ct_p5_0_102_10 ?_; refine checkKDirList_cons_tree ct_p5_0_102_11 ?_; rfl

def hp1Cert_p5_0_105 : List CertTree :=
[(B 0x483d3c 24 (P 0xaeab574b45423f) (B 0 81 (P 0x494645423f) (B 0x45 72 (P 0x5d544f4b423f) (B 0x4f 87 (B 0x4940 42 (B 0xa066 54 (P 0x63) (P 0x6c)) (B 0x4c43c057 21 (B 0x42 54 D (P 0x60)) (P 0x5842))) (P 0x57544b4942403f))))),(B 0x5249423d3734 30 (P 0x4b4643) (B 0x4c 72 (B 0x4f4e3f 54 (P 0x615143) (P 0x5451)) (B 0x673f 54 (P 0xac605143) (B 0 42 (B 0x5748 81 (P 0x63605e) (B 0 24 (P 0x4e4636) (P 0x4b4636))) (B 0x615848 24 (P 0x72634e) (B 0 81 (P 0x635b4636) (B 0x4336 39 (B 0x72 60 (B 0 66 (K 0) (P 0x45)) (P 0x4b)) (P 0x7572)))))))),(P 0x60544e494643423d37),(P 0x52494643423d),(P 0x49),(P 0x49),(B 0x4e494342 42 D (B 0xa85d5848 54 (P 0x51) (B 0x64 24 (P 0x57) (B 0 39 (B 0 66 (P 0x60) (P 0x45)) (P 0x76))))),(B 0x5752494643423d37 72 (P 0x48) (P 0x9f9c5e4f)),(B 0x52494643403d373431 30 (P 0x4b3c) (B 0x5b55 72 (P 0x9a5e584e) (B 0xa9583f 54 (P 0x99756a51) (P 0x75695451)))),(B 0x3d3c3433312422 30 (P 0x4c4948464342) (B 0 72 (B 0x4f4946433a37 81 D (P 0x5b554c48)) (B 0 9 (B 0xc03a36 81 (P 0x5a4f4c4b4845423f) (B 0x4f4b48 66 (B 0xab5e4e 54 (P 0x61) (P 0x67)) (P 0xa05e))) (B 0x4f4c3a3736 81 (P 0x5d4e4b48423f) (P 0x5d4eb8b5ac5e48)))))]

theorem checkHp1_p5_0_105 : checkKAll (5) (110) 0 105 (Nat.land 0x240008201041040048041200201 (rangeMask 0 105)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 105)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_0_105 = true := by rfl

def hp0Cert_p5_0 : List (List CertTree) := [hp1Cert_p5_0_30,hp1Cert_p5_0_39,hp1Cert_p5_0_42,hp1Cert_p5_0_54,hp1Cert_p5_0_60,hp1Cert_p5_0_66,hp1Cert_p5_0_72,hp1Cert_p5_0_81,hp1Cert_p5_0_87,hp1Cert_p5_0_102,hp1Cert_p5_0_105]

theorem checkHp0_p5_0 : checkHp0Cert (5) 0x240008201041040048041200201 0 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [9,21,24,30,39,42,54,60,66,72,81,87,102,105] hp0Cert_p5_0 = true := by
  unfold hp0Cert_p5_0
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_0_105 ?_
  rfl

def hp1Cert_p5_9_21 : List CertTree :=
[]

theorem checkHp1_p5_9_21 : checkKAll (5) (35) 9 21 (Nat.land 0x240008201041040048041200201 (rangeMask 9 21)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_21 = true := by rfl

def hp1Cert_p5_9_24 : List CertTree :=
[]

theorem checkHp1_p5_9_24 : checkKAll (5) (38) 9 24 (Nat.land 0x240008201041040048041200201 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (38) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_24 = true := by rfl

def hp1Cert_p5_9_30 : List CertTree :=
[(P 0x7b72706d67)]

theorem checkHp1_p5_9_30 : checkKAll (5) (44) 9 30 (Nat.land 0x240008201041040048041200201 (rangeMask 9 30)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_30 = true := by rfl

def hp1Cert_p5_9_39 : List CertTree :=
[(P 0x6967)]

theorem checkHp1_p5_9_39 : checkKAll (5) (53) 9 39 (Nat.land 0x240008201041040048041200201 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_39 = true := by rfl

def hp1Cert_p5_9_42 : List CertTree :=
[(P 0x6d6c6a696764),(P 0x726f6d676463),(P 0x6d6c6a696764),(B 0x6f6d6a67645a5755 30 D (B 0x6c 21 D (B 0 24 (P 0x6360) (K 0x60))))]

theorem checkHp1_p5_9_42 : checkKAll (5) (56) 9 42 (Nat.land 0x240008201041040048041200201 (rangeMask 9 42)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_42 = true := by rfl

def hp1Cert_p5_9_54 : List CertTree :=
[(P 0x6a676461),(B 0x6a67615b5855 21 (P 0x60) (B 0x8b7264 30 (P 0x5a) (X 0x5d LeafCert.inExtraK0))),(P 0x66),(B 0x6a67615855 21 (P 0x60) (B 0x8b767264 30 (P 0x635a) (K 0x6d))),(P 0x6a676461)]

theorem checkHp1_p5_9_54 : checkKAll (5) (68) 9 54 (Nat.land 0x240008201041040048041200201 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_54 = true := by rfl

def hp1Cert_p5_9_60 : List CertTree :=
[(B 0x67645b 24 D (P 0x6a5d)),(B 0x73706a67645b58575552 42 (B 0x7251 30 D (P 0x63)) (P 0x767251)),(P 0x6763605d5b5a585755),(P 0x6763605d5b5a585755),(P 0x7372706d67645b5a575552),(B 0x7b6a6764615b5857555248 30 (P 0x5a) (P 0x6c5a))]

theorem checkHp1_p5_9_60 : checkKAll (5) (74) 9 60 (Nat.land 0x240008201041040048041200201 (rangeMask 9 60)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_60 = true := by rfl

def hp1Cert_p5_9_66 : List CertTree :=
[(P 0x63605e),(B 0x5e5b5a58 21 (P 0x9367) (B 0x67 24 (P 0x63) (P 0x6463)))]

theorem checkHp1_p5_9_66 : checkKAll (5) (80) 9 66 (Nat.land 0x240008201041040048041200201 (rangeMask 9 66)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_66 = true := by rfl

def hp1Cert_p5_9_72 : List CertTree :=
[(B 0xa69373705b58554f4e4c46 30 (P 0x4b) (P 0x695a)),(B 0x554f4e4c46 30 (P 0x946d665b5a4b) (B 0x5b4b 21 (P 0x787367645d58) (B 0x51 54 (P 0x66636048) (B 0x6f6058 42 (B 0 39 (P 0xa3949372) (P 0x676357)) (P 0x7666))))),(B 0x9a6d66635b5855514e4c 21 D (P 0x60)),(P 0x5755),(P 0x5755),(P 0x726a665d),(B 0x93705b5855514f4c46 30 (P 0x6d6a5a4b) (P 0x695a4b)),(B 0x5e4f4c463d 24 (P 0x63605d5a575554514e45) (B 0x55 30 (P 0xa69f8d7867615b4b) (B 0x5b514b 54 (P 0x7b76706a666458) (B 0xa9a07b66 60 (P 0x64) (P 0x938d78)))))]

theorem checkHp1_p5_9_72 : checkKAll (5) (86) 9 72 (Nat.land 0x240008201041040048041200201 (rangeMask 9 72)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_72 = true := by rfl

def hp1Cert_p5_9_81 : List CertTree :=
[(P 0x5d5b575552),(B 0x635a575554514f4e 39 D (P 0x5b)),(B 0x635a575554514f4e 39 D (P 0x72)),(B 0x574f4e4b48 21 (P 0x5e5b555251) (B 0x51 24 (P 0x6963605d5a54) (B 0x5d 66 (P 0x635a55544c) (P 0x619f6955544c))))]

theorem checkHp1_p5_9_81 : checkKAll (5) (95) 9 81 (Nat.land 0x240008201041040048041200201 (rangeMask 9 81)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_81 = true := by rfl

def t_p5_9_87_0 : CertTree := (B 0x4c4946403f3d3a37 30 (B 0x64615b58554b 72 (P 0x7551) (P 0x75736751)) (B 0x4b 66 (P 0x3c) (B 0x55 60 (B 0x5a 39 (P 0x9378706c69615e) (B 0x70 42 (P 0x6f51a9695857) (B 0 72 (P 0x8e7573676461609f6c) (B 0xa69f906c 24 (P 0x66615b4f36) (P 0x6f5d454236))))) (B 0xa69f695d5a4e 39 (P 0x5e) (P 0x70)))))
theorem ct_p5_9_87_0 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 21 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_87_0 = true := by rfl
def t_p5_9_87_1 : CertTree := (B 0x4f4e4946403f3d3a37 30 (P 0x61605d5b54514b) (B 0x5b 66 (P 0xa66d6a676458554c3c) (B 0x513c 60 (P 0x5a5542) (B 0x605d42 39 (B 0x5545 42 (B 0 54 (P 0x72666354) (P 0x585448)) (P 0x6757)) (B 0 42 (P 0x73676357) (B 0 54 (P 0x64635848) (P 0x76736663)))))))
theorem ct_p5_9_87_1 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 24 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_87_1 = true := by rfl
def t_p5_9_87_2 : CertTree := (B 0x5b55b19f6d614c49403f3d 24 (P 0x4b) (P 0x6664))
theorem ct_p5_9_87_2 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 30 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_87_2 = true := by rfl
def t_p5_9_87_3 : CertTree := (P 0x5751)
theorem ct_p5_9_87_3 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 39 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_87_3 = true := by rfl
def t_p5_9_87_4 : CertTree := (B 0xab585249 24 (P 0x514e) (P 0x67645b4e))
theorem ct_p5_9_87_4 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 60 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_87_4 = true := by rfl
def t_p5_9_87_5 : CertTree := (B 0x4c49403f3d 24 (P 0x5b54514e4b46) (B 0x4e46 60 (P 0x67666458555242) (P 0x978d8a787066635a42)))
theorem ct_p5_9_87_5 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 66 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_87_5 = true := by rfl
def t_p5_9_87_6 : CertTree := (B 0x4f4e4946403f3d37 30 (B 0xa29f6764615b4b 39 (P 0x847b45) (P 0x847b6a45)) (B 0x4b 60 (P 0xa69378675d58554c42) (B 0x5d5142 66 (P 0x766360544c3c) (B 0x604c 39 (B 0 42 (B 0 54 (X 0 (LeafCert.neither [51,66] [(50,[(-52,-1),(-37,1)]),(35,[(-37,1),(-36,-1),(-22,-1)]),(5,[(-37,-1)]),(21,[(-36,-1)])] [51,66] [[(5,1),(35,1),(50,1),(51,1),(81,1),(96,1)],[(5,-1),(21,1),(50,-1),(65,1),(66,1),(80,1),(81,-1),(96,-1)]] 0x100020000000c000800000020 1 [(-52,-2),(-37,-2),(-36,-1),(-22,2)])) (P 0x6664635848)) (P 0xa293736757)) (B 0x5545 42 (P 0x676357) (B 0 54 (P 0x585448) (P 0x66646354)))))))
theorem ct_p5_9_87_6 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 72 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_87_6 = true := by rfl
def t_p5_9_87_7 : CertTree := (B 0x403f3d3a3937 21 (B 0x67615e5855524c4b4946 39 (B 0x5751 24 D (P 0x5d)) (B 0 24 (P 0x6c45) (B 0 72 (P 0x36) (B 0x736451 54 (B 0x4e 30 (P 0x63) (B 0 66 (P 0x3c) (P 0x60))) (P 0x694e))))) (B 0xb257514b494233 42 (P 0x8b8a8875a9a39d66) (B 0 39 (P 0x63615b55b1ab675e) (B 0 54 (P 0x6d616058) (B 0 72 (P 0x7b6f6c645a4e) (B 0x61b1ab6c 24 (P 0x4f4e) (P 0x64634e)))))))
theorem ct_p5_9_87_7 : checkOneKTree (5) (101) 9 87 0x8201041040048041200200 0x8000000000000000000200 0x1804325860a4c908964220820 81 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_87_7 = true := by rfl
def hp1Cert_p5_9_87 : List CertTree := [t_p5_9_87_0,t_p5_9_87_1,t_p5_9_87_2,t_p5_9_87_3,t_p5_9_87_4,t_p5_9_87_5,t_p5_9_87_6,t_p5_9_87_7]

theorem checkHp1_p5_9_87 : checkKAll (5) (101) 9 87 (Nat.land 0x240008201041040048041200201 (rangeMask 9 87)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_87 = true := by
  have hPc : (Nat.land 0x240008201041040048041200201 (rangeMask 9 87)) = 0x8201041040048041200200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) = 0x8000000000000000000200 := by rfl
  have hRem : (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (5))))) = 0x1804325860a4c908964220820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p5_9_87
  refine checkKAll_of_dirs (cs1 := [t_p5_9_87_4,t_p5_9_87_5,t_p5_9_87_6,t_p5_9_87_7]) (aBits := [21,24,30,39,42]) (bBits := [54,60,66,72,81]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p5_9_87_0 ?_; refine checkKDirList_cons_tree ct_p5_9_87_1 ?_; refine checkKDirList_cons_tree ct_p5_9_87_2 ?_; refine checkKDirList_cons_tree ct_p5_9_87_3 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p5_9_87_4 ?_; refine checkKDirList_cons_tree ct_p5_9_87_5 ?_; refine checkKDirList_cons_tree ct_p5_9_87_6 ?_; refine checkKDirList_cons_tree ct_p5_9_87_7 ?_; rfl

def t_p5_9_102_0 : CertTree := (B 0x423f 30 (B 0x52514c4b 66 (P 0x54) (P 0x69)) (B 0 81 (P 0x4f4c4b) (B 0x4e4b 42 (P 0x9775665a525145) (B 0xb152 54 (B 0x615d 39 (P 0x5855) (P 0x877672)) (B 0x61 66 (P 0x6a665e5a) (B 0x5a 39 (P 0x706f5e5549) (B 0 72 (P 0x7b756a5549) (P 0xa39f9a75))))))))
theorem ct_p5_9_102_0 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 21 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_102_0 = true := by rfl
def t_p5_9_102_1 : CertTree := (B 0x403a37363130 30 (B 0x45 81 (B 0x3d33 66 (B 0x665e 42 (P 0x5a554c49) (B 0xa075543f 60 (P 0x52) (B 0x78a9615b 72 D (P 0x6a)))) (P 0x5855b1aeab615e42)) (B 0x4f3d33 60 (B 0xb5a3695a5148 66 (P 0xa9786361) (B 0xa961 39 (P 0x5d) (P 0x9472))) (P 0x666454b1aeab9c61585552))) (B 0 81 (B 0x4f453d33 60 (P 0x67615e5852) (B 0xb8a3695a575148 66 (P 0x705d4e4c) (P 0x787061))) (B 0x3d33 66 (P 0x5a4eb1aba6a29f615e4542) (B 0x4c42 60 (P 0xa59a787069605a514e48) (B 0x51 42 (P 0x887b6d66605a575249) (B 0x6d6a5b5a493f 54 (P 0x6658) (B 0 72 (B 0 39 (P 0xb1a39372) (P 0x7573726764)) (B 0xb176 39 (P 0x645554) (P 0x635554)))))))))
theorem ct_p5_9_102_1 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 24 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_102_1 = true := by rfl
def t_p5_9_102_2 : CertTree := (B 0x4f403d3a36 60 (B 0xb55a48 42 (P 0x5e5149) (B 0x49 54 (P 0x6058) (B 0 24 (P 0x5d55544e453f) (B 0x544eb2553f 39 (P 0x5d) (P 0x5b))))) (P 0xa29d9c7b705846c0aeab6152))
theorem ct_p5_9_102_2 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 30 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_102_2 = true := by rfl
def t_p5_9_102_3 : CertTree := (B 0x4f 42 (B 0x6c67575149 30 (P 0x5e) (P 0x6f66)) (P 0x6749))
theorem ct_p5_9_102_3 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 39 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_102_3 = true := by rfl
def t_p5_9_102_4 : CertTree := (B 0 39 (P 0x6c6757514e) (B 0 54 (B 0x765db7b1aba57b6758 24 (P 0x6c6345) (P 0x4e45)) (B 0x7b67 60 (P 0x6c5752514e48) (B 0x55b7b15251 24 (P 0x4e4c49) (P 0x64605b4e49)))))
theorem ct_p5_9_102_4 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 42 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_9_102_4 = true := by rfl
def t_p5_9_102_5 : CertTree := (B 0 54 (P 0x9f967b5e4c) (B 0 24 (P 0x9f5e5a4e4945) (B 0x9f5e5549 30 (P 0xa954) (P 0x61))))
theorem ct_p5_9_102_5 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 66 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_102_5 = true := by rfl
def t_p5_9_102_6 : CertTree := (B 0x4f 42 (B 0xa96c67575149 30 (P 0x5e) (P 0x6f66)) (P 0x6749))
theorem ct_p5_9_102_6 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 72 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_102_6 = true := by rfl
def t_p5_9_102_7 : CertTree := (B 0x4f403d3a36 60 (P 0x675b585546c0ab615e52) (B 0xb25a5748 66 (P 0x63a9a3706961513f) (B 0xb8a6a378706961 39 D (P 0x72))))
theorem ct_p5_9_102_7 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 81 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_102_7 = true := by rfl
def t_p5_9_102_8 : CertTree := (B 0x403a37363130 30 (B 0x45 81 (B 0x3d33 66 (P 0x6d5bb1a3a26663615e4c42) (P 0x5855b1aeab615e42)) (B 0x4f3d33 60 (B 0xa373695a5148 66 (P 0x785d4e4c) (B 0xa96361 39 D (B 0 72 D (P 0x46)))) (P 0x66645b54b1aeab61585552))) (B 0 81 (B 0x4f453d33 60 (P 0x6664615e585552) (B 0xb8a3695a575148 66 (B 0xa97061 39 D (B 0 72 D (P 0x46))) (P 0x615d4e4c))) (B 0x3d33 66 (P 0x5a4eb1aeaba29f615e4542) (B 0x4c42 60 (P 0xa5a37870695a514e48) (B 0x51 42 (P 0x887b6d66605a575249) (B 0x6d6a5b5a493f 54 (P 0x6658) (B 0 72 (B 0 39 (P 0x72645446) (P 0x7573726764)) (B 0xb176 39 (P 0x75726354) (P 0x635554)))))))))
theorem ct_p5_9_102_8 : checkOneKTree (5) (116) 9 102 0x40008201041040048041200200 0x40000000000000000000000200 0x20190c325860a4c908964220800 87 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_9_102_8 = true := by rfl
def hp1Cert_p5_9_102 : List CertTree := [t_p5_9_102_0,t_p5_9_102_1,t_p5_9_102_2,t_p5_9_102_3,t_p5_9_102_4,t_p5_9_102_5,t_p5_9_102_6,t_p5_9_102_7,t_p5_9_102_8]

theorem checkHp1_p5_9_102 : checkKAll (5) (116) 9 102 (Nat.land 0x240008201041040048041200201 (rangeMask 9 102)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_102 = true := by
  have hPc : (Nat.land 0x240008201041040048041200201 (rangeMask 9 102)) = 0x40008201041040048041200200 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) = 0x40000000000000000000000200 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 102)) (5))))) = 0x20190c325860a4c908964220800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p5_9_102
  refine checkKAll_of_dirs (cs1 := [t_p5_9_102_5,t_p5_9_102_6,t_p5_9_102_7,t_p5_9_102_8]) (aBits := [21,24,30,39,42,54]) (bBits := [60,66,72,81,87]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p5_9_102_0 ?_; refine checkKDirList_cons_tree ct_p5_9_102_1 ?_; refine checkKDirList_cons_tree ct_p5_9_102_2 ?_; refine checkKDirList_cons_tree ct_p5_9_102_3 ?_; refine checkKDirList_cons_tree ct_p5_9_102_4 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p5_9_102_5 ?_; refine checkKDirList_cons_tree ct_p5_9_102_6 ?_; refine checkKDirList_cons_tree ct_p5_9_102_7 ?_; refine checkKDirList_cons_tree ct_p5_9_102_8 ?_; rfl

def hp1Cert_p5_9_105 : List CertTree :=
[(B 0x524b43403d 87 (P 0x5a514945) (B 0x4942 30 (P 0x615a4c45) (B 0x4c45 81 (P 0x4f48) (P 0x5b5854)))),(B 0x5243403d3a3736312e2b2825 81 (P 0x8a787670645bb1aeab9f5e554f2a) (B 0x2a 66 (P 0x5e574b39) (B 0 87 (B 0x4e4b4924 30 (P 0x4c) (P 0x5b)) (B 0x49 39 (B 0x646158554c46 30 (P 0x27) (B 0 54 (B 0 60 (B 0x5d4e3f 42 D (B 0 72 D (X 0 (LeafCert.neitherK0 [(2,[(-37,-1),(-22,1)])])))) (P 0x453f)) (P 0x54))) (B 0x5530 54 (P 0xa39f908d7673666146) (B 0 60 (P 0x9f906a6964635b5a4e46) (B 0xb19c948d73644e 72 (B 0x60 30 (P 0x45) (B 0 42 D (X 0 LeafCert.inExtraK0))) (P 0x6760)))))))),(B 0x9f756a615b524c494643403d3c3a3736312d2b28 66 (P 0x39) (B 0x6d 39 D (B 0x30 54 D (B 0 60 D (B 0x45 42 (P 0x48) (B 0 72 (P 0x33) (P 0x5d))))))),(P 0x8576756458524e4c49464342403d3a373631),(P 0x6f675852514c49464342403d3c3a3736),(P 0x52494645434240),(P 0x524b494645434240),(P 0x5452514c49464342403d3c3736),(P 0x55524f4c4948464342403d3c3a372e2d2b),(P 0x4e4b),(B 0x403d3a373618 81 (B 0xaca9a6a35745423f3c 21 (P 0x5243) (P 0x5d43)) (B 0 30 (B 0x46b4aeab4f45423f3c 21 (B 0x4b 24 (P 0x4e) (B 0 42 D (B 0 66 D (P 0x66)))) (P 0x524b)) (B 0x4c 21 (B 0x61524b433c 66 (P 0xa25e5a) (B 0x5a 42 (P 0x5b57) (P 0x51b5b25d5b))) (P 0x5d5451b8b5b261524b433c))))]

theorem checkHp1_p5_9_105 : checkKAll (5) (119) 9 105 (Nat.land 0x240008201041040048041200201 (rangeMask 9 105)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 105)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_9_105 = true := by rfl

def hp0Cert_p5_9 : List (List CertTree) := [hp1Cert_p5_9_21,hp1Cert_p5_9_24,hp1Cert_p5_9_30,hp1Cert_p5_9_39,hp1Cert_p5_9_42,hp1Cert_p5_9_54,hp1Cert_p5_9_60,hp1Cert_p5_9_66,hp1Cert_p5_9_72,hp1Cert_p5_9_81,hp1Cert_p5_9_87,hp1Cert_p5_9_102,hp1Cert_p5_9_105]

theorem checkHp0_p5_9 : checkHp0Cert (5) 0x240008201041040048041200201 9 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [21,24,30,39,42,54,60,66,72,81,87,102,105] hp0Cert_p5_9 = true := by
  unfold hp0Cert_p5_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_9_105 ?_
  rfl

def hp1Cert_p5_21_24 : List CertTree :=
[]

theorem checkHp1_p5_21_24 : checkKAll (5) (50) 21 24 (Nat.land 0x240008201041040048041200201 (rangeMask 21 24)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_24 = true := by rfl

def hp1Cert_p5_21_30 : List CertTree :=
[(X 0x8e8b7573726766646361 LeafCert.inExtraK0)]

theorem checkHp1_p5_21_30 : checkKAll (5) (56) 21 30 (Nat.land 0x240008201041040048041200201 (rangeMask 21 30)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 30)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 30)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_30 = true := by rfl

def hp1Cert_p5_21_39 : List CertTree :=
[(P 0x757372706f646361)]

theorem checkHp1_p5_21_39 : checkKAll (5) (65) 21 39 (Nat.land 0x240008201041040048041200201 (rangeMask 21 39)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_39 = true := by rfl

def hp1Cert_p5_21_42 : List CertTree :=
[(B 0x827673706d676158 30 (X 0x726f6c6660 LeafCert.inExtraK0) (P 0x6c6663605a)),(B 0x8278767369676661 24 (P 0x6f6360) (P 0x6f6c63)),(P 0x9788767573706d6157)]

theorem checkHp1_p5_21_42 : checkKAll (5) (68) 21 42 (Nat.land 0x240008201041040048041200201 (rangeMask 21 42)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_42 = true := by rfl

def hp1Cert_p5_21_54 : List CertTree :=
[(P 0x827b768d878478676461),(P 0x7876736a69676461)]

theorem checkHp1_p5_21_54 : checkKAll (5) (80) 21 54 (Nat.land 0x240008201041040048041200201 (rangeMask 21 54)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_54 = true := by rfl

def hp1Cert_p5_21_60 : List CertTree :=
[(B 0x9d786764615b58 54 (P 0x6951) (B 0x8476706a 39 (B 0x63 30 D (B 0 42 (P 0x5d) (X 0 LeafCert.inExtraK0))) (P 0x6f63))),(P 0x8573706d6967666463615a58514e4c),(P 0x7372706f6c6461),(P 0x7372706f6c676461),(B 0x817b73706a6764615b514e4c49 30 (P 0x6f6c69) (P 0x6f91784b))]

theorem checkHp1_p5_21_60 : checkKAll (5) (86) 21 60 (Nat.land 0x240008201041040048041200201 (rangeMask 21 60)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_60 = true := by rfl

def hp1Cert_p5_21_66 : List CertTree :=
[(B 0x7873706d6a6764615e5855524946 42 (P 0x5a57) (P 0x6f57)),(P 0x6d6a69676664615e58524b4946),(P 0x6d6461605d5855),(P 0x72706f6361605e5d58),(P 0x7573706a676664615e55524b49),(B 0x7673706d6a6764615e5855494643 30 (P 0x6f6645) (B 0x694b45 39 (P 0x57) (P 0x63)))]

theorem checkHp1_p5_21_66 : checkKAll (5) (92) 21 66 (Nat.land 0x240008201041040048041200201 (rangeMask 21 66)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_66 = true := by rfl

def hp1Cert_p5_21_72 : List CertTree :=
[(B 0x64615b58524f4c49433d37 66 (B 0x39 30 (P 0x91906d5745) (B 0xb590736d45 39 (P 0x6c6a54) (P 0x6c6a6654))) (B 0x6a 30 (B 0x918573908b7675706d 60 (P 0x423f) (P 0x4b3f)) (B 0x3c 60 (B 0xb878704b 42 (P 0x66605a51) (P 0x67605a51)) (B 0x676354b2737069423f 39 (P 0x60) (P 0x6c60))))),(B 0x676158524c4943423d 42 (P 0x887b736c918e8d87756d57) (B 0x6d66 54 (P 0x88857b76736c6a64) (P 0x8872706c938d7f7b7551))),(P 0x706a676463615d5854524f),(P 0x73706d6761605a585752),(P 0x706a676463615d5854524f),(P 0x73706967615a58514f4b494342),(B 0x6a6764615e58524f4943 30 (P 0x45) (B 0x736d 54 (P 0x82817b66) (P 0x757066)))]

theorem checkHp1_p5_21_72 : checkKAll (5) (98) 21 72 (Nat.land 0x240008201041040048041200201 (rangeMask 21 72)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_72 = true := by rfl

def hp1Cert_p5_21_81 : List CertTree :=
[(B 0x4c4946433734 30 (P 0x8e8878728d8b7675706d6764615e5b58524f) (B 0x52 72 (B 0x786a6764615e5b584f 66 (B 0x7039 39 (P 0x6966573c) (B 0x36c4733c 42 (P 0x57) (P 0x5d5a))) (P 0x6960c4c1917039)) (B 0x4f3633 39 (P 0x8e8578767573706a6764615e5b58) (B 0x58 66 (P 0x85767573706a6764615e5b3c39) (B 0x573c39 54 (P 0x8d7b736c6763514e45) (P 0x93786c6a6967634e)))))),(B 0x6a6764615e5b58524f4c494643373634 66 (P 0x737069574239) (B 0x7039 54 (P 0x544b) (B 0x7b 39 (P 0x544e) (B 0x5d453c 42 (P 0x6c51) (P 0x6651))))),(B 0x5e5857524c494643 30 (P 0x787673726a615b) (B 0x736a 54 (P 0x7876727066615b4e) (P 0x888575615b514e4b45))),(B 0x6d605e5b524c4b49 30 (P 0x665d5a514f) (P 0x736f676158514f)),(B 0x6757524c4946 30 (P 0x4b) (P 0x7675706a63615b544f4e)),(P 0x9a938e78766d605e5b574c4b49),(B 0xa06967646158a85e5b5552494643 30 (P 0x737042) (B 0x877842 54 (P 0x7b4b45) (P 0x734b45))),(B 0x6a6764615e5b58524f4c494643373634 54 (P 0x8784817f7b4b) (B 0x754b 39 (P 0x54bb9a724e45) (B 0x73453c 60 (B 0x635d 42 (P 0x51) (P 0x3f)) (P 0x66635d))))]

theorem checkHp1_p5_21_81 : checkKAll (5) (107) 21 81 (Nat.land 0x240008201041040048041200201 (rangeMask 21 81)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_81 = true := by rfl

def hp1Cert_p5_21_87 : List CertTree :=
[(B 0x4e4c4946 81 (B 0x605d5a575451 30 (P 0x756652) (P 0x695552)) (B 0x5b5855524f 30 (P 0x5d5a) (B 0x64614b 60 (P 0x695d) (P 0x70675d)))),(B 0x615a55524e4c 39 (P 0x6a645b5854) (B 0x5b54 60 (P 0x5d58) (B 0x645d 42 (P 0x60) D))),(P 0x706a615b585552514c4b4946),(P 0x5b5a585551),(B 0x676155524c4943 39 (P 0x70645b5845) (B 0x755b45 60 (P 0x5d5a4e) (P 0xa673645d584e)))]

theorem checkHp1_p5_21_87 : checkKAll (5) (113) 21 87 (Nat.land 0x240008201041040048041200201 (rangeMask 21 87)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 87)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_87 = true := by rfl

def hp1Cert_p5_21_102 : List CertTree :=
[(B 0x46433d3a3734312a2524 30 (B 0x524f4e4b27 42 (P 0x605a5451) (B 0 66 (P 0x58554c49) (B 0xae66 39 (P 0x5e58) (P 0xa39d5d58)))) (B 0xab524f 87 (B 0x554e3f2d 72 (P 0x676461585149) (B 0x6451 54 (P 0x877b49) (B 0xb5ae9f67 81 D (P 0x614b)))) (B 0x55 39 (B 0x584e423c30 81 (B 0xae614b45 42 (P 0x5b) (P 0x48)) (P 0x70615b4b)) (B 0x58 72 (B 0x493c 54 (P 0x60514e3f) (P 0x7b756a67543f)) (B 0x3c 54 (P 0x646354514e493f) (B 0xb5ae936c67634e3f 60 (B 0x5d 66 (P 0x57) (B 0 81 (P 0x4b) (B 0 42 (P 0x48) (X 0 LeafCert.inExtraK0)))) (P 0x705d))))))),(B 0x55524f4c4b4946433f3d 87 (P 0x5a58514e) (B 0x5842 39 (P 0x5b54514e45) (B 0x5b45 54 (P 0x54) (B 0 66 (P 0x6f61) (P 0x7b6d))))),(B 0x5855524c4946433d37363431 72 (P 0x6a64615e5b3c) (B 0x643c 54 (P 0x615e544b3f) (B 0x5b4e 66 (P 0x57544b42) (P 0x767372615e544b)))),(B 0x615e5b5855524c4946433d3a373634 60 (B 0x9390724845 72 (P 0x663c) (B 0x5d3c 54 (P 0x3f) (B 0 66 D (X 0 LeafCert.inExtraK0)))) (P 0x5a4845)),(P 0x4e4c494643),(P 0x8873706d695d514e4c4b4946),(P 0x6461524e4c4b494643),(B 0x67645855524c4946433d 42 (P 0x6fa3786661) (P 0x887b78756151)),(B 0x615e5b5855524c4946433a373634 60 (B 0x544845 54 (P 0x3f) (P 0x5d)) (P 0x5a574845)),(B 0x55524e4c4b494643 72 (P 0x64615b5851) (B 0x6451 54 (P 0x6754) (B 0x6954 39 (P 0x45) (B 0x58 42 D (B 0 81 (P 0x48) (P 0x6f))))))]

theorem checkHp1_p5_21_102 : checkKAll (5) (128) 21 102 (Nat.land 0x240008201041040048041200201 (rangeMask 21 102)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 102)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_102 = true := by rfl

def hp1Cert_p5_21_105 : List CertTree :=
[(B 0x433d3a37342e28 30 (B 0x4f454227 39 (P 0x5d5a575452514e4b) (B 0 87 (P 0x57555452514e4b) (B 0xac554e 42 (P 0x58545251) (P 0xa0605a585251)))) (B 0xae524f4c3c 81 (P 0x5e5b5a57544b423936) (B 0x6136 66 (P 0x6d665b5a4b48) (B 0xb15b5a 54 (P 0x75736a6766645855) (B 0 60 (B 0x706c694b 72 D (B 0x733f 39 (B 0x63 42 (P 0x5d) (B 0 87 (X 0 LeafCert.inExtraK0) (P 0x30))) (P 0x6f63))) (B 0x7354b2706a4b 42 (B 0x5d 39 (B 0 72 (P 0x3f) (B 0 87 (K 0) (P 0x30))) (P 0x63)) (P 0x6f645d))))))),(B 0xab5251 42 (B 0x666157 24 (P 0x4e) (B 0x604f 54 D (P 0x6d))) (P 0x9f666157)),(B 0x52433d3c3734 24 (B 0x73706ab564615b58554e4c4946 42 (B 0x72 81 D (P 0x48)) (P 0x33)) (B 0x64554c494642 81 (P 0x36) (B 0 42 (P 0x7673706a5e5b48) (B 0x9f766a5b33 60 (B 0x5d 66 (P 0x4b45) (P 0x5a45)) D)))),(B 0x57524843423d3c3734 81 (B 0x615e4f 24 (P 0x736d674946) (P 0x36)) (B 0x61 24 (P 0x36) (B 0x9f7b6d675bae5e4c46 39 (B 0x5d 54 (P 0x66) (B 0 60 (B 0 66 (P 0x45) (B 0 72 D (K 0))) (P 0x60))) (P 0x5d)))),(B 0x7b61575243 39 (B 0x937558 24 (P 0x42) (P 0x7372544946)) (P 0x51)),(B 0x7b61575243 39 (B 0x937558 24 (P 0x42) (P 0x60544946)) (P 0x51)),(P 0x9f5ea8615751),(B 0x52433d3c3734 24 (B 0xb564615b58554e4c4946 42 D (P 0x67)) (B 0x64554c4946 81 (P 0x36) (P 0xb561))),(B 0x4324 39 (P 0xae9a605a5754514e4b) (B 0 87 (P 0x946c605a5754514e4b) (B 0x4e 42 (P 0x5a585754514b) (B 0x5851 81 (B 0xb1ae615e575442 30 (P 0x524c) (P 0x5b45)) (P 0x605db5b1ae615a5754)))))]

theorem checkHp1_p5_21_105 : checkKAll (5) (131) 21 105 (Nat.land 0x240008201041040048041200201 (rangeMask 21 105)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 105)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_21_105 = true := by rfl

def hp0Cert_p5_21 : List (List CertTree) := [hp1Cert_p5_21_24,hp1Cert_p5_21_30,hp1Cert_p5_21_39,hp1Cert_p5_21_42,hp1Cert_p5_21_54,hp1Cert_p5_21_60,hp1Cert_p5_21_66,hp1Cert_p5_21_72,hp1Cert_p5_21_81,hp1Cert_p5_21_87,hp1Cert_p5_21_102,hp1Cert_p5_21_105]

theorem checkHp0_p5_21 : checkHp0Cert (5) 0x240008201041040048041200201 21 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [24,30,39,42,54,60,66,72,81,87,102,105] hp0Cert_p5_21 = true := by
  unfold hp0Cert_p5_21
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_21_105 ?_
  rfl

def hp1Cert_p5_24_30 : List CertTree :=
[]

theorem checkHp1_p5_24_30 : checkKAll (5) (59) 24 30 (Nat.land 0x240008201041040048041200201 (rangeMask 24 30)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_30 = true := by rfl

def hp1Cert_p5_24_39 : List CertTree :=
[(P 0x8576756d6c69676664)]

theorem checkHp1_p5_24_39 : checkKAll (5) (68) 24 39 (Nat.land 0x240008201041040048041200201 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_39 = true := by rfl

def hp1Cert_p5_24_42 : List CertTree :=
[(X 0x976f6c6a6664635d5b LeafCert.inExtraK0),(P 0x85827b76736f6d6764)]

theorem checkHp1_p5_24_42 : checkKAll (5) (71) 24 42 (Nat.land 0x240008201041040048041200201 (rangeMask 24 42)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_42 = true := by rfl

def hp1Cert_p5_24_54 : List CertTree :=
[(B 0x76706a67645855 39 (P 0x726c5d) (P 0x726c69635d)),(P 0x5755)]

theorem checkHp1_p5_24_54 : checkKAll (5) (83) 24 54 (Nat.land 0x240008201041040048041200201 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_54 = true := by rfl

def hp1Cert_p5_24_60 : List CertTree :=
[(B 0x706a6766645b5a524f4c4b494846 42 (B 0x6957 39 D (K 0)) (P 0x756f57)),(B 0x78767573706a67645b57524f 30 (P 0x635d) (P 0x54)),(B 0x7b76759178706a67645b524f4c4b494846 39 (P 0x726c6354) (B 0x5d544e 42 (K 0) (P 0x57)))]

theorem checkHp1_p5_24_60 : checkKAll (5) (89) 24 60 (Nat.land 0x240008201041040048041200201 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_60 = true := by rfl

def hp1Cert_p5_24_66 : List CertTree :=
[(P 0x6a696663605d),(B 0x6d67605e5a 30 (X 0x7b75 LeafCert.inExtraK0) (P 0x706964635d)),(B 0x6a6664615e5a5855 39 (P 0x54) (B 0 42 (B 0 30 (P 0x635d) (P 0x695d57)) (P 0x7b76706f)))]

theorem checkHp1_p5_24_66 : checkKAll (5) (95) 24 66 (Nat.land 0x240008201041040048041200201 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_66 = true := by rfl

def hp1Cert_p5_24_72 : List CertTree :=
[(B 0x6d614f4c46403f 60 (B 0x917842 42 (P 0x64aca09f70675e) (B 0xa05a 54 (B 0x5851 39 (P 0x4e) (X 0 (LeafCert.neitherK0 [(57,[(-15,1),(-10,1)]),(51,[(-28,-3),(-16,-1),(-15,-4),(-4,-4)]),(50,[(-28,-1),(-22,1),(-15,-1),(-4,-1)]),(44,[(-28,1),(-22,-2)]),(14,[(-22,-1)]),(21,[(-15,-1)])]))) (P 0x75706f6a645d5851))) (B 0x8d7067645855524b42 39 (P 0x57b27360) (B 0x736045 42 (P 0x57) (B 0x69 54 (P 0x6351) (P 0x5d51))))),(B 0x4f4e46 30 (P 0x6c6a6461605b55514c4b) (B 0x6f605e5d5b55514c4b 42 (B 0 54 (P 0xa39493737266) (P 0x645848)) (P 0x75736757))),(B 0x6d6c6766605854 30 (P 0x5e5d57) (P 0x76756f6a6463)),(B 0x76726f6661605854 30 (P 0x5e5d57) (K 0x6a6463)),(B 0x784f46 30 (P 0x7573706a66645a58524c) (P 0x605da067645b5a58524c4b)),(B 0x4f4c46403f 60 (B 0x8d706d67645b58524b42 54 (B 0x7b66 42 (P 0x575148) (P 0x5d5a51)) (B 0xa6976963 42 (P 0x5a) (P 0x48))) (B 0x7870694b42 39 (P 0x6c6a67645b55) (B 0x736d6c675b45 42 (B 0x5e57 54 (P 0x5851) (X 0x7b75 (LeafCert.neitherK0 [(14,[(-22,2),(-15,1),(-3,1)]),(21,[(-22,-1)])]))) (B 0x5e57 54 (P 0x5851) (P 0x766a645d)))))]

theorem checkHp1_p5_24_72 : checkKAll (5) (101) 24 72 (Nat.land 0x240008201041040048041200201 (rangeMask 24 72)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_72 = true := by rfl

def hp1Cert_p5_24_81 : List CertTree :=
[(B 0x554f4c49463d3a3937 72 (B 0x6764615e5b58 42 (P 0x8b8878767573706d) (B 0xc1663f 54 (P 0x4e4b) (B 0x7b544b 60 (P 0x6f48) (B 0x6f5a 39 D (P 0x6c))))) (B 0x36 42 (P 0x8b7b7675706d669c999693673f) (B 0x9167613f 54 (P 0x706d5b5a) (B 0x7b75544e 39 (P 0x5e5d5b) (P 0x936c))))),(P 0x69635e5d5a57),(B 0x67615b584f4c4946 54 (P 0x786fa3938d7b76706d66) (B 0xa37b6648 39 (P 0x574e) (B 0x726d6a5e4e 60 (P 0x4b) (K 0x5d5a)))),(P 0x766f6a67615d5b54514f4e4c4b49),(B 0x78674f4e4c4946 39 (B 0x9d706c69605e5b57 54 (P 0x4b) (P 0x48)) (P 0x63605e5d5a57)),(P 0x69635e5d5a57),(B 0x4c463d3a3937 42 (B 0x6758 54 (P 0xafa3917b76736a645ba8966d) (B 0x7b666148 60 (B 0x784bb86f649c6d42 39 (P 0x4e) (P 0x726c)) (P 0x6d8e8d75735b5a54514b42))) (B 0xa867583f 54 (P 0xa6a3a29c7b766d666148) (B 0x9a7b6148 39 (P 0x5e5a57544e) (P 0xa39c8476726c66645e))))]

theorem checkHp1_p5_24_81 : checkKAll (5) (110) 24 81 (Nat.land 0x240008201041040048041200201 (rangeMask 24 81)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_81 = true := by rfl

def hp1Cert_p5_24_87 : List CertTree :=
[(B 0x4f4c494645403d3736 42 (P 0x6f69a39c9a6661605a3f) (B 0x9c615a 72 (P 0x6966605855) (B 0x60 66 (B 0x6a67665542 39 D (P 0x5d)) (P 0x7570a6a3a2946642)))),(B 0x4540 42 (B 0xa36c66605d574e493f 30 (P 0x69635e4f) (P 0x99756f69634f)) (B 0x674f49 30 (P 0x6c6aa3a29c96936d5e5a46) (B 0x46 54 (P 0x66615d514e4b) (P 0xa3a29a94937b75735e584e)))),(B 0x60574e 39 D (B 0x5d 54 (P 0x5854) (B 0xa36c676658 60 (P 0x9c94766452) (P 0x6452)))),(B 0x7b766f665e 30 (P 0x5b) (P 0x84756a)),(P 0x6d696460),(B 0x4945 30 (B 0xa3665e5a 60 (B 0x78ab6d6952 39 (P 0x76615d) (P 0x615d5b51)) (P 0x525148)) (B 0xa397665a4c 54 (P 0x78736f615e4e4b) (B 0xb1615e4e 60 (P 0x696348) (B 0x78765b 39 (P 0x63) (X 0x706a LeafCert.inExtraK0))))),(B 0x4540 42 (B 0xa36c6766605d574e493f 30 (P 0x69634f) (P 0x6f6d69634f)) (B 0x4f49 30 (P 0x7573a5a39c96936c67605e5a46) (B 0x46 54 (P 0x9c93917b75726c675e584e) (B 0xa39475726c675d58514e4b 60 (P 0x5b) (P 0x6964))))),(B 0xa35a5551393736 42 (P 0x9a9469666160) (B 0x9c756160 60 (P 0x64) (P 0x6a69)))]

theorem checkHp1_p5_24_87 : checkKAll (5) (116) 24 87 (Nat.land 0x240008201041040048041200201 (rangeMask 24 87)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_87 = true := by rfl

def t_p5_24_102_0 : CertTree := (B 0x403a3736 81 (B 0xab524f49484645 42 (P 0x5da9a375605a51) (B 0x9d6661 87 (P 0x5b544e) (B 0x54 54 (P 0x6c55) (B 0 39 (B 0x4e 72 D (P 0x64)) (B 0x554e 72 D (P 0x5d)))))) (B 0x5a 39 (B 0xaba96d615e524f4946 87 (P 0x5b5442) (P 0x55543c)) (B 0x4f 87 (P 0xa3695d55524e3c) (B 0xa3554e4942 42 (B 0x5b52 54 (B 0 72 (B 0xb875b2b1584b 60 (P 0x817b6f) (P 0x887b63)) (B 0xab584b 60 (B 0 66 (P 0x888775b8b251) (P 0x7b706a645e51)) (B 0xb25d 66 (P 0x5e57) (P 0x6451)))) (B 0 72 (P 0x7b70644cb175584b) (P 0x948875b2b17b584b))) (B 0xab61523f 54 (B 0x7b 72 (B 0xb24b 60 (P 0xb176756f) (P 0xb176705d)) (P 0x9375584b)) (B 0xb175b2ac7b 72 (B 0x5d 60 (B 0 66 (K 0) (P 0x63)) (P 0x6f)) (P 0x645d)))))))
theorem ct_p5_24_102_0 : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 30 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_24_102_0 = true := by rfl
def t_p5_24_102_1 : CertTree := (B 0x4f4e42403f3c 81 (P 0x4b49463d) (B 0 66 (P 0x93786c5db1aeaba261) (B 0 42 (P 0x937563b2a36657483a) (B 0x493a 60 (P 0x695d5b5a585552) (B 0x6f5d5b4c 72 (B 0 54 (X 0xb176 (LeafCert.neitherK0 [(81,[(-37,1),(-36,1),(-22,-1),(-21,1),(-7,-1),(-6,-2)]),(66,[(-37,-1),(-22,-1),(-6,-1)]),(65,[(-37,1)]),(50,[(-22,1)]),(35,[(-52,-1)]),(51,[(-36,-1)])])) (P 0x7573726658)) (B 0xb167 54 (P 0x73726663) (P 0x75737263)))))))
theorem ct_p5_24_102_1 : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 39 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_24_102_1 = true := by rfl
private abbrev v_p5_24_102_2 := verifyTree (5) (131) 24 102 18 false (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) 
def t_p5_24_102_2ll : CertTree := D
theorem ct_p5_24_102_2ll : v_p5_24_102_2 24 0x40008200000000048001000000 0x40008201041040048001000000 0x200201000200000004000904004000 0x200201000200000004000904004000 [(0x200000000000000000000100004000,0x1000200000004000800000000),(0x200000000000000000004000000,0)] t_p5_24_102_2ll = true := by rfl
def t_p5_24_102_2lr : CertTree := (P 0x42)
theorem ct_p5_24_102_2lr : v_p5_24_102_2 24 0x40008000000000048001000000 0x40008001041040048001000000 0x200201000200000004000904004000 0x200201000200000004000904004000 [(0x200000000000000000000100004000,0x1000200000004000800000000),(0x200000000000000000004000000,0)] t_p5_24_102_2lr = true := by rfl
def t_p5_24_102_2l : CertTree := (B 0x7673726d67645e5b58554f4e4c49463a37 81 t_p5_24_102_2ll t_p5_24_102_2lr)
theorem ct_p5_24_102_2l : v_p5_24_102_2 25 0x40000000000000048001000000 0x40008201041040048001000000 0x204201908325860a4c108904204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2l = true :=
  verifyTree_B (Pr1 := 0x40008000000000048001000000) (Pc1 := 0x40008201041040048001000000) (rem1 := 0x204201800325860a4c000904204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x200201000200000004000904004000) (m2 := 0x200201000200000004000904004000) (c2 := [(0x200000000000000000000100004000,0x1000200000004000800000000),(0x200000000000000000004000000,0)]) rfl rfl rfl ct_p5_24_102_2ll ct_p5_24_102_2lr
def t_p5_24_102_2rll : CertTree := (P 0x57)
theorem ct_p5_24_102_2rll : v_p5_24_102_2 23 0x40000200040000040001000000 0x40000201041040040001000000 0x200001108121860a4c108100004000 0x200001100121860a48008100004000 [(0x100000800200008000000000,0),(0x120000048000000000000,0),(0x200001000000000000000100004000,0),(0x60000000000000000,0),(0x1000800000000000000,0)] t_p5_24_102_2rll = true := by rfl
def t_p5_24_102_2rlr : CertTree := (B 0x60 60 (P 0x5a514b45) (B 0x675e5a45 54 (P 0x6354) (B 0x54 72 (P 0x513f) (K 0x3f))))
theorem ct_p5_24_102_2rlr : v_p5_24_102_2 23 0x40000200000000040001000000 0x40000201001040040001000000 0x200001108121860a4c108100004000 0x200001100121860a48008100004000 [(0x100000800200008000000000,0),(0x120000048000000000000,0),(0x200001000000000000000100004000,0),(0x60000000000000000,0),(0x1000800000000000000,0)] t_p5_24_102_2rlr = true := by rfl
def t_p5_24_102_2rl : CertTree := (B 0x4cc1bd615b4f4846423d 66 t_p5_24_102_2rll t_p5_24_102_2rlr)
theorem ct_p5_24_102_2rl : v_p5_24_102_2 24 0x40000200000000040001000000 0x40000201041040040001000000 0x204201108325860a4c108904204000 0x204200000021060840000104204000 [(0x60000000000000000,0),(0x1000800000000000000,0),(0x20000040000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rl = true :=
  verifyTree_B (Pr1 := 0x40000200000000040001000000) (Pc1 := 0x40000201041040040001000000) (rem1 := 0x204201108125860a4c108904204000) (m1 := 0x204200000021060840000104204000) (c1 := [(0x60000000000000000,0),(0x1000800000000000000,0),(0x20000040000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x200001108121860a4c108100004000) (m2 := 0x200001100121860a48008100004000) (c2 := [(0x100000800200008000000000,0),(0x120000048000000000000,0),(0x200001000000000000000100004000,0),(0x60000000000000000,0),(0x1000800000000000000,0)]) rfl rfl rfl ct_p5_24_102_2rll ct_p5_24_102_2rlr
def t_p5_24_102_2rrllll : CertTree := (P 0x9f9a75706963575145)
theorem ct_p5_24_102_2rrllll : v_p5_24_102_2 20 0x40000001041040040001000000 0x40000001041040040001000000 0x20420010830400020c108104204000 0x204200000100000008000104204000 [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrllll = true :=
  verifyTree_P (Pr1 := 0x40000001041040040001000000) (Pc1 := 0x40000001041040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000100000008000104204000) (c1 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrlllr : CertTree := (P 0x706f64635e585752514b)
theorem ct_p5_24_102_2rrlllr : v_p5_24_102_2 20 0x40000001001040040001000000 0x40000001001040040001000000 0x20420010830400020c108104204000 0x204200000100000008000104204000 [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlllr = true :=
  verifyTree_P (Pr1 := 0x40000001001040040001000000) (Pc1 := 0x40000001001040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000100000008000104204000) (c1 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrlll : CertTree := (B 0 66 t_p5_24_102_2rrllll t_p5_24_102_2rrlllr)
theorem ct_p5_24_102_2rrlll : v_p5_24_102_2 21 0x40000001001040040001000000 0x40000001041040040001000000 0x20420010830400020c108104204000 0x204200000100000008000104204000 [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlll = true :=
  verifyTree_B (Pr1 := 0x40000001001040040001000000) (Pc1 := 0x40000001041040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000100000008000104204000) (c1 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000100000008000104204000) (c2 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrllll ct_p5_24_102_2rrlllr
def t_p5_24_102_2rrllrl : CertTree := (P 0x7b75706f695e585752514b)
theorem ct_p5_24_102_2rrllrl : v_p5_24_102_2 20 0x40000001040040040001000000 0x40000001040040040001000000 0x20420010830400020c108104204000 0x204200000100000008000104204000 [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrllrl = true :=
  verifyTree_P (Pr1 := 0x40000001040040040001000000) (Pc1 := 0x40000001040040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000100000008000104204000) (c1 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrllrr : CertTree := (P 0x6a6964635e575145)
theorem ct_p5_24_102_2rrllrr : v_p5_24_102_2 20 0x40000001000040040001000000 0x40000001000040040001000000 0x20420010830400020c108104204000 0x204200000100000008000104204000 [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrllrr = true :=
  verifyTree_P (Pr1 := 0x40000001000040040001000000) (Pc1 := 0x40000001000040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000100000008000104204000) (c1 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrllr : CertTree := (B 0 66 t_p5_24_102_2rrllrl t_p5_24_102_2rrllrr)
theorem ct_p5_24_102_2rrllr : v_p5_24_102_2 21 0x40000001000040040001000000 0x40000001040040040001000000 0x20420010830400020c108104204000 0x204200000100000008000104204000 [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrllr = true :=
  verifyTree_B (Pr1 := 0x40000001000040040001000000) (Pc1 := 0x40000001040040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000100000008000104204000) (c1 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000100000008000104204000) (c2 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrllrl ct_p5_24_102_2rrllrr
def t_p5_24_102_2rrll : CertTree := (B 0x46 60 t_p5_24_102_2rrlll t_p5_24_102_2rrllr)
theorem ct_p5_24_102_2rrll : v_p5_24_102_2 22 0x40000001000040040001000000 0x40000001041040040001000000 0x20420010830400020c108104204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrll = true :=
  verifyTree_B (Pr1 := 0x40000001000040040001000000) (Pc1 := 0x40000001041040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000100000008000104204000) (c2 := [(0x100000008000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrlll ct_p5_24_102_2rrllr
def t_p5_24_102_2rrlrll : CertTree := (P 0xab9f9a998d766957514b45)
theorem ct_p5_24_102_2rrlrll : v_p5_24_102_2 20 0x40000000041040040001000000 0x40000000041040040001000000 0x20420010830400020c108104204000 0x20420000000000020c100104204000 [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlrll = true :=
  verifyTree_P (Pr1 := 0x40000000041040040001000000) (Pc1 := 0x40000000041040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x20420000000000020c100104204000) (c1 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrlrlr : CertTree := (X 0xbd6f69635e585752514b (LeafCert.neitherK0 [(14,[(-58,1),(-52,-1)])]))
theorem ct_p5_24_102_2rrlrlr : v_p5_24_102_2 20 0x40000000001040040001000000 0x40000000001040040001000000 0x20420010830400020c108104204000 0x20420000000000020c100104204000 [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlrlr = true :=
  verifyTree_X (Pr1 := 0x40000000001040040001000000) (Pc1 := 0x40000000001040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x20420000000000020c100104204000) (c1 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20020010030400000c008104004000) (m2 := 0x20020010030400000c008104004000) (c2 := [(0x200200100200000000008104004000,0x10400000c000000000000)]) rfl rfl rfl rfl
def t_p5_24_102_2rrlrl : CertTree := (B 0 66 t_p5_24_102_2rrlrll t_p5_24_102_2rrlrlr)
theorem ct_p5_24_102_2rrlrl : v_p5_24_102_2 21 0x40000000001040040001000000 0x40000000041040040001000000 0x20420010830400020c108104204000 0x20420000000000020c100104204000 [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlrl = true :=
  verifyTree_B (Pr1 := 0x40000000001040040001000000) (Pc1 := 0x40000000041040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x20420000000000020c100104204000) (c1 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x20420000000000020c100104204000) (c2 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrlrll ct_p5_24_102_2rrlrlr
def t_p5_24_102_2rrlrrl : CertTree := (P 0x766f6a69645e5d5852514b)
theorem ct_p5_24_102_2rrlrrl : v_p5_24_102_2 20 0x40000000040040040001000000 0x40000000040040040001000000 0x20420010830400020c108104204000 0x20420000000000020c100104204000 [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlrrl = true :=
  verifyTree_P (Pr1 := 0x40000000040040040001000000) (Pc1 := 0x40000000040040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x20420000000000020c100104204000) (c1 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrlrrr : CertTree := (X 0x9f6a64635e5d57514b45 LeafCert.inExtraK0)
theorem ct_p5_24_102_2rrlrrr : v_p5_24_102_2 20 0x40000000000040040001000000 0x40000000000040040001000000 0x20420010830400020c108104204000 0x20420000000000020c100104204000 [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlrrr = true :=
  verifyTree_X (Pr1 := 0x40000000000040040001000000) (Pc1 := 0x40000000000040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x20420000000000020c100104204000) (c1 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x204000008100000000008100204000) (m2 := 0x204000008100000000008100204000) (c2 := [(0x200000008000000000000100004000,0x4000000100000000008000200000)]) rfl rfl rfl rfl
def t_p5_24_102_2rrlrr : CertTree := (B 0 66 t_p5_24_102_2rrlrrl t_p5_24_102_2rrlrrr)
theorem ct_p5_24_102_2rrlrr : v_p5_24_102_2 21 0x40000000000040040001000000 0x40000000040040040001000000 0x20420010830400020c108104204000 0x20420000000000020c100104204000 [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlrr = true :=
  verifyTree_B (Pr1 := 0x40000000000040040001000000) (Pc1 := 0x40000000040040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x20420000000000020c100104204000) (c1 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x20420000000000020c100104204000) (c2 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrlrrl ct_p5_24_102_2rrlrrr
def t_p5_24_102_2rrlr : CertTree := (B 0x7b75 60 t_p5_24_102_2rrlrl t_p5_24_102_2rrlrr)
theorem ct_p5_24_102_2rrlr : v_p5_24_102_2 22 0x40000000000040040001000000 0x40000000041040040001000000 0x20420010830400020c108104204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrlr = true :=
  verifyTree_B (Pr1 := 0x40000000000040040001000000) (Pc1 := 0x40000000041040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x20420000000000020c100104204000) (c2 := [(0x200100000000000,0),(0xc000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrlrl ct_p5_24_102_2rrlrr
def t_p5_24_102_2rrl : CertTree := (B 0 72 t_p5_24_102_2rrll t_p5_24_102_2rrlr)
theorem ct_p5_24_102_2rrl : v_p5_24_102_2 23 0x40000000000040040001000000 0x40000001041040040001000000 0x20420010830400020c108104204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrl = true :=
  verifyTree_B (Pr1 := 0x40000000000040040001000000) (Pc1 := 0x40000001041040040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000000000000000104204000) (c2 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrll ct_p5_24_102_2rrlr
def t_p5_24_102_2rrrlll : CertTree := (P 0x58b8ab996957514b45)
theorem ct_p5_24_102_2rrrlll : v_p5_24_102_2 20 0x40000001041000040001000000 0x40000001041000040001000000 0x20420010830400020c108104204000 0x204200000204000008100104204000 [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrlll = true :=
  verifyTree_P (Pr1 := 0x40000001041000040001000000) (Pc1 := 0x40000001041000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000204000008100104204000) (c1 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrrllr : CertTree := (P 0x706f69645e585752514b)
theorem ct_p5_24_102_2rrrllr : v_p5_24_102_2 20 0x40000001001000040001000000 0x40000001001000040001000000 0x20420010830400020c108104204000 0x204200000204000008100104204000 [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrllr = true :=
  verifyTree_P (Pr1 := 0x40000001001000040001000000) (Pc1 := 0x40000001001000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000204000008100104204000) (c1 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrrll : CertTree := (B 0 66 t_p5_24_102_2rrrlll t_p5_24_102_2rrrllr)
theorem ct_p5_24_102_2rrrll : v_p5_24_102_2 21 0x40000001001000040001000000 0x40000001041000040001000000 0x20420010830400020c108104204000 0x204200000204000008100104204000 [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrll = true :=
  verifyTree_B (Pr1 := 0x40000001001000040001000000) (Pc1 := 0x40000001041000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000204000008100104204000) (c1 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000204000008100104204000) (c2 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrrlll ct_p5_24_102_2rrrllr
def t_p5_24_102_2rrrlrl : CertTree := (P 0x6f6a64635e5d585752514b)
theorem ct_p5_24_102_2rrrlrl : v_p5_24_102_2 20 0x40000001040000040001000000 0x40000001040000040001000000 0x20420010830400020c108104204000 0x204200000204000008100104204000 [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrlrl = true :=
  verifyTree_P (Pr1 := 0x40000001040000040001000000) (Pc1 := 0x40000001040000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000204000008100104204000) (c1 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrrlrr : CertTree := (P 0x9f6f6a64635e5d57514b45)
theorem ct_p5_24_102_2rrrlrr : v_p5_24_102_2 20 0x40000001000000040001000000 0x40000001000000040001000000 0x20420010830400020c108104204000 0x204200000204000008100104204000 [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrlrr = true :=
  verifyTree_P (Pr1 := 0x40000001000000040001000000) (Pc1 := 0x40000001000000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000204000008100104204000) (c1 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_2rrrlr : CertTree := (B 0 66 t_p5_24_102_2rrrlrl t_p5_24_102_2rrrlrr)
theorem ct_p5_24_102_2rrrlr : v_p5_24_102_2 21 0x40000001000000040001000000 0x40000001040000040001000000 0x20420010830400020c108104204000 0x204200000204000008100104204000 [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrlr = true :=
  verifyTree_B (Pr1 := 0x40000001000000040001000000) (Pc1 := 0x40000001040000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000204000008100104204000) (c1 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000204000008100104204000) (c2 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrrlrl ct_p5_24_102_2rrrlrr
def t_p5_24_102_2rrrl : CertTree := (B 0x7b75 60 t_p5_24_102_2rrrll t_p5_24_102_2rrrlr)
theorem ct_p5_24_102_2rrrl : v_p5_24_102_2 22 0x40000001000000040001000000 0x40000001041000040001000000 0x20420010830400020c108104204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrl = true :=
  verifyTree_B (Pr1 := 0x40000001000000040001000000) (Pc1 := 0x40000001041000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000204000008100104204000) (c2 := [(0x100000000000,0x4000000000000000000),(0x8000000000000,0x200000000000000000000),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrrll ct_p5_24_102_2rrrlr
def t_p5_24_102_2rrrrll : CertTree := (X 0x5ebdab7045 (LeafCert.neitherK0 [(14,[(-28,-1),(-10,-1),(-3,-2)]),(21,[(-3,1)])]))
theorem ct_p5_24_102_2rrrrll : v_p5_24_102_2 20 0x40000000041000040001000000 0x40000000041000040001000000 0x204000100204000204008100204000 0x204000000200000000000100204000 [(0x200000000200000000000100004000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrrll = true :=
  verifyTree_X (Pr1 := 0x40000000041000040001000000) (Pc1 := 0x40000000041000040001000000) (rem1 := 0x204000100204000204008100204000) (m1 := 0x204000000200000000000100204000) (c1 := [(0x200000000200000000000100004000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x204000000204000204008100204000) (m2 := 0x204000000204000204008100204000) (c2 := [(0x4000000004000200008000200000,0),(0x200000000200000004000100004000,0)]) rfl rfl rfl rfl
def t_p5_24_102_2rrrrlr : CertTree := (P 0x5d524b45)
theorem ct_p5_24_102_2rrrrlr : v_p5_24_102_2 20 0x40000000040000040001000000 0x40000000040000040001000000 0x204000100204000204008100204000 0x204000000200000000000100204000 [(0x200000000200000000000100004000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrrlr = true := by rfl
def t_p5_24_102_2rrrrl : CertTree := (B 0x57 60 t_p5_24_102_2rrrrll t_p5_24_102_2rrrrlr)
theorem ct_p5_24_102_2rrrrl : v_p5_24_102_2 21 0x40000000040000040001000000 0x40000000041000040001000000 0x204000100204000204008100204000 0x204000000000000000000100204000 [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrrl = true :=
  verifyTree_B (Pr1 := 0x40000000040000040001000000) (Pc1 := 0x40000000041000040001000000) (rem1 := 0x204000100204000204008100204000) (m1 := 0x204000000000000000000100204000) (c1 := [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x204000100204000204008100204000) (m2 := 0x204000000200000000000100204000) (c2 := [(0x200000000200000000000100004000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrrrll ct_p5_24_102_2rrrrlr
def t_p5_24_102_2rrrrrl : CertTree := (P 0x5d524b45)
theorem ct_p5_24_102_2rrrrrl : v_p5_24_102_2 20 0x40000000001000040001000000 0x40000000001000040001000000 0x204000100004000204008100204000 0x204000000000000000000100204000 [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrrrl = true := by rfl
def t_p5_24_102_2rrrrrr : CertTree := (K 0x9a8876645e45)
theorem ct_p5_24_102_2rrrrrr : v_p5_24_102_2 20 0x40000000000000040001000000 0x40000000000000040001000000 0x204000100004000204008100204000 0x204000000000000000000100204000 [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrrrr = true :=
  verifyTree_K (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000000000000040001000000) (rem1 := 0x204000100004000204008100204000) (m1 := 0x204000000000000000000100204000) (c1 := [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x200000100000000200008100004000) (m2 := 0x200000100000000200008100004000) (c2 := [(0x200000100000000200008100004000,0)]) rfl rfl rfl
def t_p5_24_102_2rrrrr : CertTree := (B 0x57 60 t_p5_24_102_2rrrrrl t_p5_24_102_2rrrrrr)
theorem ct_p5_24_102_2rrrrr : v_p5_24_102_2 21 0x40000000000000040001000000 0x40000000001000040001000000 0x204000100204000204008100204000 0x204000000000000000000100204000 [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000000001000040001000000) (rem1 := 0x204000100204000204008100204000) (m1 := 0x204000000000000000000100204000) (c1 := [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x204000100004000204008100204000) (m2 := 0x204000000000000000000100204000) (c2 := [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrrrrl ct_p5_24_102_2rrrrrr
def t_p5_24_102_2rrrr : CertTree := (B 0xb87b6a5846 66 t_p5_24_102_2rrrrl t_p5_24_102_2rrrrr)
theorem ct_p5_24_102_2rrrr : v_p5_24_102_2 22 0x40000000000000040001000000 0x40000000041000040001000000 0x20420010830400020c108104204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000000041000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x204000100204000204008100204000) (m2 := 0x204000000000000000000100204000) (c2 := [(0x200000000000000000000100004000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrrrl ct_p5_24_102_2rrrrr
def t_p5_24_102_2rrr : CertTree := (B 0 72 t_p5_24_102_2rrrl t_p5_24_102_2rrrr)
theorem ct_p5_24_102_2rrr : v_p5_24_102_2 23 0x40000000000000040001000000 0x40000001041000040001000000 0x20420010830400020c108104204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000001041000040001000000) (rem1 := 0x20420010830400020c108104204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000000000000000104204000) (c2 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrrl ct_p5_24_102_2rrrr
def t_p5_24_102_2rr : CertTree := (B 0x66605b4f4836 54 t_p5_24_102_2rrl t_p5_24_102_2rrr)
theorem ct_p5_24_102_2rr : v_p5_24_102_2 24 0x40000000000000040001000000 0x40000001041040040001000000 0x204201108325860a4c108904204000 0x204200000021060840000104204000 [(0x60000000000000000,0),(0x1000800000000000000,0),(0x20000040000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2rr = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000001041040040001000000) (rem1 := 0x204201108325860a4c108904204000) (m1 := 0x204200000021060840000104204000) (c1 := [(0x60000000000000000,0),(0x1000800000000000000,0),(0x20000040000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20420010830400020c108104204000) (m2 := 0x204200000000000000000104204000) (c2 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rrl ct_p5_24_102_2rrr
def t_p5_24_102_2r : CertTree := (B 0x554e4937 81 t_p5_24_102_2rl t_p5_24_102_2rr)
theorem ct_p5_24_102_2r : v_p5_24_102_2 25 0x40000000000000040001000000 0x40008201041040040001000000 0x204201908325860a4c108904204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2r = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40000201041040040001000000) (rem1 := 0x204201908325860a4c108904204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x204201108325860a4c108904204000) (m2 := 0x204200000021060840000104204000) (c2 := [(0x60000000000000000,0),(0x1000800000000000000,0),(0x20000040000000000000,0),(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2rl ct_p5_24_102_2rr
def t_p5_24_102_2 : CertTree := (B 0x40 39 t_p5_24_102_2l t_p5_24_102_2r)
theorem ct_p5_24_102_2 : v_p5_24_102_2 26 0x40000000000000040001000000 0x40008201041040048001000000 0x20420190c325860a4c108904204000 0x204200000000000000000104204000 [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p5_24_102_2 = true :=
  verifyTree_B (Pr1 := 0x40000000000000040001000000) (Pc1 := 0x40008201041040048001000000) (rem1 := 0x20420190c325860a4c108904204000) (m1 := 0x204200000000000000000104204000) (c1 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x204201908325860a4c108904204000) (m2 := 0x204200000000000000000104204000) (c2 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2l ct_p5_24_102_2r
theorem ct_p5_24_102_2_k : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 42 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_24_102_2 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000000040001000000) (Pc2 := 0x40008201041040048001000000) (r2 := 0x30420190c325860a4c108944224000) (m2 := 0) (c2 := []) (r3 := 0x20420190c325860a4c108904204000) (m3 := 0x204200000000000000000104204000) (c3 := [(0x200000000000000000000100004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p5_24_102_2
def t_p5_24_102_3 : CertTree := (B 0x7b75664f4240 39 (P 0x55544e4b49) (B 0x7258544e49 66 (B 0x766f 60 (P 0x63514c4b45) (P 0x57524c4b45)) (B 0xb1766f 60 (P 0x57524c4b45) (P 0x63514c4b45))))
theorem ct_p5_24_102_3 : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 54 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_24_102_3 = true := by rfl
def t_p5_24_102_4 : CertTree := (P 0xacab78706d695e5a57524f)
theorem ct_p5_24_102_4 : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 60 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) false t_p5_24_102_4 = true := by rfl
def t_p5_24_102_5 : CertTree := (P 0xacab78706d695e5a5752)
theorem ct_p5_24_102_5 : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 66 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_24_102_5 = true := by rfl
def t_p5_24_102_6 : CertTree := (B 0x7b75664f4240 39 (P 0x55544e4b49) (B 0x7258544e49 60 (B 0x766f 66 (P 0x63514c4b45) (P 0x57524c4b45)) (B 0xb1766f 66 (P 0x57524c4b45) (P 0x63514c4b45))))
theorem ct_p5_24_102_6 : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 72 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_24_102_6 = true := by rfl
private abbrev v_p5_24_102_7 := verifyTree (5) (131) 24 102 21 true (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) 
def t_p5_24_102_7l : CertTree := (P 0x73706f6967645e5b554e49)
theorem ct_p5_24_102_7l : v_p5_24_102_7 25 0x40000200000000008001000000 0x40008201041040008001000000 0x20020110812186084c908804004000 0x200200100100800008808004004000 [(0x100000008000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)] t_p5_24_102_7l = true :=
  verifyTree_P (Pr1 := 0x40008200000000008001000000) (Pc1 := 0x40008201041040008001000000) (rem1 := 0x20020100012106084c800804004000) (m1 := 0x200200000100000008800004004000) (c1 := [(0x100000008000000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_7rl : CertTree := (P 0x736a67645e)
theorem ct_p5_24_102_7rl : v_p5_24_102_7 24 0x40000200040000000001000000 0x40000201041040000001000000 0x200201108020860044908804004000 0x200200100020860040808004004000 [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)] t_p5_24_102_7rl = true := by rfl
def t_p5_24_102_7rrl : CertTree := (P 0xac6c69645e5a45)
theorem ct_p5_24_102_7rrl : v_p5_24_102_7 23 0x40000200001000000001000000 0x40000201001040000001000000 0x200201108020860044908804004000 0x200200100020860040808004004000 [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)] t_p5_24_102_7rrl = true :=
  verifyTree_P (Pr1 := 0x40000200001000000001000000) (Pc1 := 0x40000201001040000001000000) (rem1 := 0x200201108020800044908804004000) (m1 := 0x200200100020800040808004004000) (c1 := [(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p5_24_102_7rrr : CertTree := (B 0xac695e5a5745 54 (P 0x6d54) (B 0x54 72 (P 0x513f) (K 0x3f)))
theorem ct_p5_24_102_7rrr : v_p5_24_102_7 23 0x40000200000000000001000000 0x40000201000040000001000000 0x200201108020860044908804004000 0x200200100020860040808004004000 [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)] t_p5_24_102_7rrr = true := by rfl
def t_p5_24_102_7rr : CertTree := (B 0 60 t_p5_24_102_7rrl t_p5_24_102_7rrr)
theorem ct_p5_24_102_7rr : v_p5_24_102_7 24 0x40000200000000000001000000 0x40000201001040000001000000 0x200201108020860044908804004000 0x200200100020860040808004004000 [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)] t_p5_24_102_7rr = true :=
  verifyTree_B (Pr1 := 0x40000200000000000001000000) (Pc1 := 0x40000201001040000001000000) (rem1 := 0x200201108020860044908804004000) (m1 := 0x200200100020860040808004004000) (c1 := [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)]) (r2 := 0x200201108020860044908804004000) (m2 := 0x200200100020860040808004004000) (c2 := [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_p5_24_102_7rrl ct_p5_24_102_7rrr
def t_p5_24_102_7r : CertTree := (B 0x705b554e49 66 t_p5_24_102_7rl t_p5_24_102_7rr)
theorem ct_p5_24_102_7r : v_p5_24_102_7 25 0x40000200000000000001000000 0x40008201041040000001000000 0x20020110812186084c908804004000 0x200200100100800008808004004000 [(0x100000008000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)] t_p5_24_102_7r = true :=
  verifyTree_B (Pr1 := 0x40000200000000000001000000) (Pc1 := 0x40000201041040000001000000) (rem1 := 0x20020110812186084c908804004000) (m1 := 0x200200100100800008808004004000) (c1 := [(0x100000008000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)]) (r2 := 0x200201108020860044908804004000) (m2 := 0x200200100020860040808004004000) (c2 := [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_p5_24_102_7rl ct_p5_24_102_7rr
def t_p5_24_102_7 : CertTree := (B 0x6146c04f4c423d3a 39 t_p5_24_102_7l t_p5_24_102_7r)
theorem ct_p5_24_102_7 : v_p5_24_102_7 26 0x40000200000000000001000000 0x40008201041040008001000000 0x204201908125860a4c908804204000 0x204200000000000000000004204000 [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)] t_p5_24_102_7 = true :=
  verifyTree_B (Pr1 := 0x40000200000000000001000000) (Pc1 := 0x40008201041040008001000000) (rem1 := 0x204201908125860a4c908804204000) (m1 := 0x204200000000000000000004204000) (c1 := [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) (r2 := 0x20020110812186084c908804004000) (m2 := 0x200200100100800008808004004000) (c2 := [(0x100000008000000000000,0),(0x100000800000008000000000,0),(0x200000000000000000004000000,0x800000000000),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_p5_24_102_7l ct_p5_24_102_7r
theorem ct_p5_24_102_7_k : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 81 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_24_102_7 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000200000000000001000000) (Pc2 := 0x40008201041040008001000000) (r2 := 0x304201908125860a4c908944224000) (m2 := 0) (c2 := []) (r3 := 0x204201908125860a4c908804204000) (m3 := 0x204200000000000000000004204000) (c3 := [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_p5_24_102_7
def t_p5_24_102_8 : CertTree := (B 0x4e42403f3c 81 (P 0x4b49463d) (B 0x4f 66 (P 0x93786c5db1aeaba261) (B 0 60 (P 0x695d5a5552) (B 0x6f6c605d4c 42 (P 0x5b57483a) (B 0x3a 72 (B 0 54 (X 0x7646 (LeafCert.neitherK0 [(81,[(-52,-1),(-22,1),(-21,-1),(-6,1),(-4,-1)]),(66,[(-37,-1),(-22,1)]),(65,[(-37,1),(-21,1)]),(50,[(-37,1)]),(35,[(-52,1)]),(51,[(-36,1)])])) (P 0x7573726658)) (B 0xb167 54 (P 0x75726663) (P 0x75737263)))))))
theorem ct_p5_24_102_8 : checkOneKTree (5) (131) 24 102 0x40008201041040048041000000 0x40000000000000000001000000 0x30420190c325860a4c908944224000 87 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) true t_p5_24_102_8 = true := by rfl
def hp1Cert_p5_24_102 : List CertTree := [t_p5_24_102_0,t_p5_24_102_1,t_p5_24_102_2,t_p5_24_102_3,t_p5_24_102_4,t_p5_24_102_5,t_p5_24_102_6,t_p5_24_102_7,t_p5_24_102_8]

theorem checkHp1_p5_24_102 : checkKAll (5) (131) 24 102 (Nat.land 0x240008201041040048041200201 (rangeMask 24 102)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_102 = true := by
  have hPc : (Nat.land 0x240008201041040048041200201 (rangeMask 24 102)) = 0x40008201041040048041000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) = 0x40000000000000000001000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (5))))) = 0x30420190c325860a4c908944224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p5_24_102
  refine checkKAll_of_dirs (cs1 := [t_p5_24_102_5,t_p5_24_102_6,t_p5_24_102_7,t_p5_24_102_8]) (aBits := [30,39,42,54,60]) (bBits := [66,72,81,87]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p5_24_102_0 ?_; refine checkKDirList_cons_tree ct_p5_24_102_1 ?_; refine checkKDirList_cons_tree ct_p5_24_102_2_k ?_; refine checkKDirList_cons_tree ct_p5_24_102_3 ?_; refine checkKDirList_cons_tree ct_p5_24_102_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_p5_24_102_5 ?_; refine checkKDirList_cons_tree ct_p5_24_102_6 ?_; refine checkKDirList_cons_tree ct_p5_24_102_7_k ?_; refine checkKDirList_cons_tree ct_p5_24_102_8 ?_; rfl

def hp1Cert_p5_24_105 : List CertTree :=
[(B 0x524f4c4b4946 42 (P 0x5554514e) (B 0 66 (P 0x5b5855) (B 0xa266 81 (P 0x51) (P 0x5b5857)))),(B 0x55524f4c494643403a3736 54 (P 0xb89690817b6458) (B 0x643f 81 (P 0x5739) (B 0x7561 66 (P 0x5d5848) (B 0x4b 60 (P 0x5d5845) (P 0x76736c5d4e))))),(B 0x57524c4643403c3a3736 60 (P 0x9a6f604e45) (P 0x9a6f605b4e45)),(B 0x9a7b55524f4c464340 42 D (P 0x5449)),(P 0x696463524f4e4c46),(B 0x756755524f4c4643 42 (P 0x5149) (P 0x5149)),(B 0x755752 66 D (P 0x705e)),(B 0x524c4643403c3736 54 (P 0x908d8a817b5d553f) (B 0x57553f 72 (P 0x6c5d58514942) (B 0x5842 60 (B 0x9a766f69644e 66 (P 0x48) (B 0 81 (P 0x39) (X 0 LeafCert.inExtraK0))) (P 0x76605d5b4e45)))),(B 0x43423f3c 87 (P 0x5d5a5754514e4b) (B 0 42 (B 0x72695d5a5754514e4b45 39 D (P 0x636046)) (B 0x51 30 (B 0x524f4b463d 54 (P 0x6764544c49) (P 0x5d57544eb264)) (B 0x524c4b4540 81 (P 0x5d5a574f4e) (B 0x5a4f 66 (P 0x706661) (P 0x6c5da9976361))))))]

theorem checkHp1_p5_24_105 : checkKAll (5) (134) 24 105 (Nat.land 0x240008201041040048041200201 (rangeMask 24 105)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 105)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 105)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_24_105 = true := by rfl

def hp0Cert_p5_24 : List (List CertTree) := [hp1Cert_p5_24_30,hp1Cert_p5_24_39,hp1Cert_p5_24_42,hp1Cert_p5_24_54,hp1Cert_p5_24_60,hp1Cert_p5_24_66,hp1Cert_p5_24_72,hp1Cert_p5_24_81,hp1Cert_p5_24_87,hp1Cert_p5_24_102,hp1Cert_p5_24_105]

theorem checkHp0_p5_24 : checkHp0Cert (5) 0x240008201041040048041200201 24 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [30,39,42,54,60,66,72,81,87,102,105] hp0Cert_p5_24 = true := by
  unfold hp0Cert_p5_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_24_105 ?_
  rfl

def hp1Cert_p5_30_42 : List CertTree :=
[(P 0x8b7875726f6a6664636160)]

theorem checkHp1_p5_30_42 : checkKAll (5) (77) 30 42 (Nat.land 0x240008201041040048041200201 (rangeMask 30 42)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_42 = true := by rfl

def hp1Cert_p5_30_54 : List CertTree :=
[(P 0x66a39a948e85827b78766d6a5b5855524f)]

theorem checkHp1_p5_30_54 : checkKAll (5) (89) 30 54 (Nat.land 0x240008201041040048041200201 (rangeMask 30 54)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 54)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_54 = true := by rfl

def hp1Cert_p5_30_60 : List CertTree :=
[(P 0x857b767573706d6a63615b5a55),(P 0x6f6c6a666463615e5d5a)]

theorem checkHp1_p5_30_60 : checkKAll (5) (95) 30 60 (Nat.land 0x240008201041040048041200201 (rangeMask 30 60)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_60 = true := by rfl

def hp1Cert_p5_30_66 : List CertTree :=
[(P 0x7b78767573706a66615b5755524f4e4c4b46),(P 0xa3756f6c69666361605e5d5b585752514f4c4b),(B 0x9d91786d61524f4c4b46 39 (P 0x554e) (B 0x6c 42 (B 0x5e 54 (P 0x6a64635d5751) (P 0x6a5d585751)) (B 0x5e57 54 (P 0x6a5d5851) (X 0x87766f51 (LeafCert.neither [21,14] [(44,[(-22,1)])] [21,14] [[(21,1),(44,1),(51,1),(57,1),(74,1),(80,1)],[(14,1),(44,1),(50,1),(51,1),(81,1),(87,1)]] 0x104000208100000200000 1 [(-22,-4)])))))]

theorem checkHp1_p5_30_66 : checkKAll (5) (101) 30 66 (Nat.land 0x240008201041040048041200201 (rangeMask 30 66)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 66)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_66 = true := by rfl

def hp1Cert_p5_30_72 : List CertTree :=
[(B 0x736d6a6764615b55524f4c4642403d 54 (B 0x7260 60 (B 0x7863 42 (P 0x514b483f) (P 0x514e483f)) (P 0x5ab2aca9a3787563)) (B 0x9a757260544e45 42 (P 0x48) (P 0x66))),(B 0x706664615b5a5755524e4c48464240 54 (P 0x69635d58514b45) (P 0x5e5d58514b45)),(B 0x605b5a5855544e4c46 42 (P 0x7b756a69645e5d575251) D),(B 0x6661605a5755524e4c48464240 54 (P 0x887b7675706a645e5845) (P 0x706f6964635d58514b45)),(B 0x7866614c4b46 39 (B 0x8872706a67645b524f45 42 (B 0 60 (P 0x48) (P 0x57)) (P 0x51)) (B 0x6c675b5145 42 (B 0 60 (B 0x69635d5752 54 (P 0x5e58) (P 0x5e58)) (B 0x52 54 (P 0x75706a69645d58) (P 0x887b7064635d58))) (B 0 60 (B 0x52 54 (P 0x70948e756f5d58) (X 0x6f69645d58 (LeafCert.neither [21] [(57,[(-22,-1)])] [57] [[(21,1),(26,1),(32,-1),(44,1),(50,1),(51,1),(57,2),(74,1),(80,1),(81,1),(86,1)]] 0 1 [(-22,-1)]))) D)))]

theorem checkHp1_p5_30_72 : checkKAll (5) (107) 30 72 (Nat.land 0x240008201041040048041200201 (rangeMask 30 72)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_72 = true := by rfl

def hp1Cert_p5_30_81 : List CertTree :=
[(B 0x8d757364615e5b55524f4c46403d 54 (P 0x4b) (P 0x887872706d634e)),(B 0x666160 66 (P 0x5e) (P 0x695e)),(B 0x706966615754524f4c 54 (P 0x6c60554b) (B 0x948d78766d55 39 (P 0x5d) (K 0x51))),(B 0x665e4f4c45 60 (B 0x6d5a5248 54 (P 0x696361605b58) (B 0x75 39 (P 0x5554) (K 0x948e87766a5b))) D),(B 0x8d7364615e5b55524f4c4645403d 42 (P 0x3f) (P 0x918b6d))]

theorem checkHp1_p5_30_81 : checkKAll (5) (116) 30 81 (Nat.land 0x240008201041040048041200201 (rangeMask 30 81)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_81 = true := by rfl

def hp1Cert_p5_30_87 : List CertTree :=
[(B 0x6d64615e5b5855524f4c463d3731 60 (P 0x8e8b827f7b73726a5a) (B 0x73726a5a 42 (B 0xc4948e827876 54 (B 0 66 (B 0 72 (P 0x36) (X 0 LeafCert.inExtraK0)) (P 0x3c)) (P 0x48)) D)),(B 0x7b67615b5855524f4c49463d37 54 (P 0x8b82787673706a64) (P 0x787573af938d8b76706d3f)),(P 0x635d5b55524f4c4846),(P 0x695d5b5a5857555452514f45),(B 0x706a66615b5855524f4c49463d 54 (P 0x60544b483f) (P 0x6057514e4b483f)),(B 0x64615b5855524c4946 54 (P 0x847b7675726d) (P 0x7b75726d544b)),(B 0x5855524f4c493d3937312e 39 (B 0x9c64615e30 42 (P 0x8e8b88787572706a67) (B 0x6d33 60 (P 0x8b88787572706a) D)) (B 0x30 72 (P 0x635d4b36) (B 0x64 54 (B 0x6d4e 42 (P 0x7b76706a66615b) (B 0x759a8d87847b76613f33 60 (P 0x51) D)) (P 0x8b887875706a619c916d639a7b4e))))]

theorem checkHp1_p5_30_87 : checkKAll (5) (122) 30 87 (Nat.land 0x240008201041040048041200201 (rangeMask 30 87)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 87)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_87 = true := by rfl

def hp1Cert_p5_30_102 : List CertTree :=
[(B 0x4f4e4c4946403d 42 (B 0x665d5a585452513f 81 D (P 0x75)) (B 0xa26d5e5852 87 (P 0x5a42) (B 0x5b 54 (P 0x857b6c4b45) (B 0x644b 81 (B 0x5a48 66 D (B 0 72 (B 0 60 (K 0) (P 0x63)) (P 0x6c))) (P 0x726c61))))),(B 0x67616058524f4c49464540 81 (P 0x48) (B 0x665a 54 (B 0x4b 66 (P 0x5d57) (P 0x5d57)) (P 0x705e4b))),(B 0x6d6c55544f4b4542 72 (B 0x7b75 60 (P 0x6f635e5d5246) (P 0x5d5251)) (B 0x7b75 66 (B 0x8d766f4c 60 (P 0x5146) (X 0x46 LeafCert.inExtraK0)) (P 0x93766f6a4c))),(P 0x5d555452514f4e4b49),(P 0x5d555452514e4b49),(B 0x544f4e494845423f 54 (P 0x88857b756d6c5d40) (B 0x6f69635d5a5540 66 (P 0x7861) (B 0x61 60 (P 0x70) (B 0x5b 72 D (P 0x46))))),(B 0x645ba25a54524f4e4c494645 81 (P 0x48) (B 0x6a 54 (B 0x4b 60 (B 0 72 (P 0x51) (P 0x5d)) (P 0x69)) (P 0x6d4b)))]

theorem checkHp1_p5_30_102 : checkKAll (5) (137) 30 102 (Nat.land 0x240008201041040048041200201 (rangeMask 30 102)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 102)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_102 = true := by rfl

def hp1Cert_p5_30_105 : List CertTree :=
[(B 0x5a555451 42 (P 0x5752) (B 0x5b 60 (P 0x6964) D)),(B 0x605a5754514b484542403c 66 (P 0x4c) (B 0 54 (P 0xae756f6966635d) (B 0 72 (P 0x9c948e7b756f6d67) (P 0x7b726646)))),(P 0x58575554514b4542403f),(B 0x554b45 72 (P 0x4f) (B 0x734f46 54 (P 0x5b54) (B 0x7854 66 (K 0x5a524c49) (K 0x5aa5704c49)))),(B 0x755e585554514b4542403f 60 (B 0x9d7243 72 D (B 0 66 (K 0x4c49) (K 0x4c49))) D),(B 0x66605d5a5754514e4b423f3c 60 (P 0x5243) D),(B 0x4b423f3c3a302d2a 39 (P 0x635d5a5754514f4e4c2e) (B 0x45 87 (P 0x5b5a575554514f4e4c37) (B 0x4e 42 (P 0x58575554514f4c31) (B 0x51 72 (B 0x46b7b4aeab6755524f 54 (P 0x57) (P 0x7b5d)) (B 0x6f6ca3a09d9a97949169674f 60 (P 0x5243) (P 0x6d43))))))]

theorem checkHp1_p5_30_105 : checkKAll (5) (140) 30 105 (Nat.land 0x240008201041040048041200201 (rangeMask 30 105)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 105)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_30_105 = true := by rfl

def hp0Cert_p5_30 : List (List CertTree) := [hp1Cert_p5_30_42,hp1Cert_p5_30_54,hp1Cert_p5_30_60,hp1Cert_p5_30_66,hp1Cert_p5_30_72,hp1Cert_p5_30_81,hp1Cert_p5_30_87,hp1Cert_p5_30_102,hp1Cert_p5_30_105]

theorem checkHp0_p5_30 : checkHp0Cert (5) 0x240008201041040048041200201 30 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [39,42,54,60,66,72,81,87,102,105] hp0Cert_p5_30 = true := by
  unfold hp0Cert_p5_30
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_30_105 ?_
  rfl

def hp1Cert_p5_39_42 : List CertTree :=
[]

theorem checkHp1_p5_39_42 : checkKAll (5) (86) 39 42 (Nat.land 0x240008201041040048041200201 (rangeMask 39 42)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 42)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_42 = true := by rfl

def hp1Cert_p5_39_54 : List CertTree :=
[(P 0x9a97948b887b7675737269676664615e5b5a5857554f4e49)]

theorem checkHp1_p5_39_54 : checkKAll (5) (98) 39 54 (Nat.land 0x240008201041040048041200201 (rangeMask 39 54)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 54)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_54 = true := by rfl

def hp1Cert_p5_39_60 : List CertTree :=
[(B 0x8878767060 54 (P 0x6a) (P 0x736c6361)),(P 0x787672706f6961605e5b5a585755)]

theorem checkHp1_p5_39_60 : checkKAll (5) (104) 39 60 (Nat.land 0x240008201041040048041200201 (rangeMask 39 60)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 60)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_60 = true := by rfl

def hp1Cert_p5_39_66 : List CertTree :=
[(B 0x5e58554f4c49 60 (B 0x857870695d5a4b 54 (P 0x61) (X 0x736c LeafCert.inExtraK0)) (P 0x948878757372706d6a69645b5a574e)),(B 0x729d918e887875736d5b5857554f4c494645 54 (P 0x6154514b48) (P 0x6a5d4e4b48))]

theorem checkHp1_p5_39_66 : checkKAll (5) (110) 39 66 (Nat.land 0x240008201041040048041200201 (rangeMask 39 66)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 66)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_66 = true := by rfl

def hp1Cert_p5_39_72 : List CertTree :=
[(B 0x674f4946 66 (B 0x4542 60 (P 0x8b817873726f6d5b5a5752514e4b48) (P 0xa075726c9f8e8d8478706d615b5a52)) (B 0x6d6c6a645e5b5554524c4542 54 (P 0x978e8875737266) (P 0x978e88857675664e))),(P 0x7b78736f6c69676460),(B 0x67554f4c494645 54 (P 0x8b8876a39c827b78737266645e4b) (B 0x94695aa37b75736c66574b 60 (P 0x5b) D))]

theorem checkHp1_p5_39_72 : checkKAll (5) (116) 39 72 (Nat.land 0x240008201041040048041200201 (rangeMask 39 72)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 72)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_72 = true := by rfl

def hp1Cert_p5_39_81 : List CertTree :=
[(B 0x615b58554c4b49 60 (P 0x726d998d8776755a) (B 0x9993755a 72 (P 0x6d6a67664e) (B 0x6c6a665d4e 54 D (B 0 66 D (K 0))))),(P 0x696463615e5d5a5857),(P 0x6c6463615e5d5a5857),(P 0x69676664615e5b57554f)]

theorem checkHp1_p5_39_81 : checkKAll (5) (125) 39 81 (Nat.land 0x240008201041040048041200201 (rangeMask 39 81)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 81)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_81 = true := by rfl

def hp1Cert_p5_39_87 : List CertTree :=
[(B 0x403c3a37 81 (B 0x48423f36 72 (B 0x78756f69676663ac6c5d544e 54 (P 0x49) (P 0x4946)) (B 0 54 (B 0x947b67665e4b46 66 (P 0x8d787675736c) (P 0xa28b7876756154)) (B 0x9467664b46 66 (P 0x8a7875726c615e5d54) (B 0x69605554 60 (P 0x6c6a615e514c) (P 0x6f6c6a615e5d))))) (B 0x9c615e554f463d 54 (P 0x948e88757372938d8b817b6758) (B 0 72 (P 0xa99493766c67665842) (P 0x9f757260b2af9a946c6664423f)))),(B 0x76a29c7b675e5d584f464240 60 (P 0x887573726c6463) D),(P 0x75706f6d695e5d5a58574f4c),(P 0x6f6c6651aca37b755e5d58554f4e464240),(B 0x946f69615e5d484645 54 (P 0x6c) (B 0 72 (P 0x64) (P 0x6c64)))]

theorem checkHp1_p5_39_87 : checkKAll (5) (131) 39 87 (Nat.land 0x240008201041040048041200201 (rangeMask 39 87)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 87)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_87 = true := by rfl

def hp1Cert_p5_39_102 : List CertTree :=
[(B 0x4f4c463c373634 66 (P 0x85827863605d5754514e4b) (B 0x57 87 (B 0x6f6663605d5a544e42 54 D (P 0x55)) (B 0 54 (P 0xa26c6663605d5a544e3f) (B 0x60585554 72 (P 0x857b786c6a67666451) (B 0xae9c756c66514e 60 (P 0x5d) (B 0x76 81 (K 0x5a45) (K 0x5a45))))))),(B 0x6c5e5d58 72 (P 0x6766) (P 0x76757372)),(B 0x49 72 (P 0x6766635e5b52514f) (B 0x5e4f4e 66 (P 0x6c6a9a94786f695a584c4b) (B 0x78704c 54 (P 0x76736f69635d5a58) (X 0x9c6f635d585554 LeafCert.inExtraK0)))),(B 0x604e 54 (P 0x635e5d585554) (B 0x6d5d585554 60 (P 0x6361) (P 0x6361))),(P 0x52514f),(B 0x5e49 66 (P 0x6c635da38778695a584e4c4b) (B 0x704c 54 (P 0x8178736f6a695d5a58) (B 0x9c5d585554 72 (P 0x6663514f) (X 0x736f6a634e (LeafCert.inExtraNotLoss 0x200001100000800040000020000000 3 [(-51,7),(-7,8)]))))),(B 0x6c5e5d58 72 (P 0x6766) (P 0x76757372))]

theorem checkHp1_p5_39_102 : checkKAll (5) (146) 39 102 (Nat.land 0x240008201041040048041200201 (rangeMask 39 102)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_102 = true := by rfl

def hp1Cert_p5_39_105 : List CertTree :=
[(B 0xae524f4e4c46433a3433 54 (P 0x3f) (B 0x6455 72 (B 0x7b756a66 66 (P 0x8872) (P 0x726d57)) (B 0 87 (B 0x6c6a5442 81 (P 0x5a58574b) (P 0x8e88755e48)) (P 0x72709c99966c6a585442)))),(B 0x55524f4e494643 42 (P 0x5d5a) (B 0x9f6d67 60 (P 0x5e5d45) D)),(B 0x5445 72 (P 0x85736c674eaca097817b66524f) (B 0x6c67524f 66 (P 0x9796736f645d5a57554b) (B 0x7657554b 42 (B 0x9a75736d6049 81 (P 0x5a) (P 0x48)) (B 0x9a736d 81 (P 0x584846) (P 0x5b5a5846))))),(P 0x57a3977873706966615d5a554b),(P 0x878478756c5e5d5a5752514e4b48),(B 0x55524f4643 42 (P 0xa39f766c6a644e49) (B 0x6a645449 66 (P 0x5d5a574b) (P 0x6f6c6058574b))),(B 0x6663605d5a5754514e4b45423f3633 72 (P 0x6a52) (B 0x726c52 66 (P 0x644c49) (P 0x6d4c49)))]

theorem checkHp1_p5_39_105 : checkKAll (5) (149) 39 105 (Nat.land 0x240008201041040048041200201 (rangeMask 39 105)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 105)) (5))))) (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) hp1Cert_p5_39_105 = true := by rfl

def hp0Cert_p5_39 : List (List CertTree) := [hp1Cert_p5_39_42,hp1Cert_p5_39_54,hp1Cert_p5_39_60,hp1Cert_p5_39_66,hp1Cert_p5_39_72,hp1Cert_p5_39_81,hp1Cert_p5_39_87,hp1Cert_p5_39_102,hp1Cert_p5_39_105]

theorem checkHp0_p5_39 : checkHp0Cert (5) 0x240008201041040048041200201 39 (inExtraK0 (5)) (inExtra (5)) (inLoss (5)) [42,54,60,66,72,81,87,102,105] hp0Cert_p5_39 = true := by
  unfold hp0Cert_p5_39
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p5_39_105 ?_
  rfl

end Gk04
