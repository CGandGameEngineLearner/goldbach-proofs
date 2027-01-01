import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p57_0_2 : List CertTree :=
[]

theorem checkHp1_p57_0_2 : checkKAll (57) (59) 0 2 (Nat.land 0x180400886102c205 (rangeMask 0 2)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 2)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 2)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 2)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_2 = true := by rfl

def hp1Cert_p57_0_14 : List CertTree :=
[(P 0x8a898886)]

theorem checkHp1_p57_0_14 : checkKAll (57) (71) 0 14 (Nat.land 0x180400886102c205 (rangeMask 0 14)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_14 = true := by rfl

def hp1Cert_p57_0_15 : List CertTree :=
[(B 0x948d8b8a87868483 2 (P 0x81) (B 0 9 (P 0x85) (X 0 LeafCert.inExtraK0)))]

theorem checkHp1_p57_0_15 : checkKAll (57) (72) 0 15 (Nat.land 0x180400886102c205 (rangeMask 0 15)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (peelOutside (72) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_15 = true := by rfl

def hp1Cert_p57_0_17 : List CertTree :=
[(P 0x92918d),(P 0x7877767170),(P 0x8a)]

theorem checkHp1_p57_0_17 : checkKAll (57) (74) 0 17 (Nat.land 0x180400886102c205 (rangeMask 0 17)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 17)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 17)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_17 = true := by rfl

def hp1Cert_p57_0_24 : List CertTree :=
[(B 0x8483 14 (P 0x89) (P 0x928d8b)),(P 0x8b),(P 0x8b),(P 0x908b)]

theorem checkHp1_p57_0_24 : checkKAll (57) (81) 0 24 (Nat.land 0x180400886102c205 (rangeMask 0 24)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_24 = true := by rfl

def hp1Cert_p57_0_29 : List CertTree :=
[(B 0x938c85837c7573716b 17 (P 0x7d) (P 0x9086)),(P 0x8e8d8a868380),(X 0x918d8a868380 LeafCert.inExtraK0),(P 0x7b7a77),(P 0x7b77)]

theorem checkHp1_p57_0_29 : checkKAll (57) (86) 0 29 (Nat.land 0x180400886102c205 (rangeMask 0 29)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_29 = true := by rfl

def hp1Cert_p57_0_30 : List CertTree :=
[(B 0x86838280 15 (X 0x7f LeafCert.inExtraK0) (P 0x8d7f)),(B 0x8a86837c7b7775 2 (P 0x72) (B 0 9 D (B 0 17 (P 0x7d) (B 0 24 (P 0x76) (B 0 14 (B 0x7e 15 (X 0x807f LeafCert.inExtraK0) (X 0x807f LeafCert.inExtraK0)) (B 0x8d7e 15 (X 0x7f LeafCert.inExtraK0) (P 0x807f)))))))]

theorem checkHp1_p57_0_30 : checkKAll (57) (87) 0 30 (Nat.land 0x180400886102c205 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (87) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_30 = true := by rfl

def hp1Cert_p57_0_35 : List CertTree :=
[(B 0x8c7774716b686765 14 (P 0x6f) (P 0xa495908daea8a5938e8980)),(P 0x848380757471),(P 0x8b838281807f7d),(P 0x817b77),(B 0x8777716b68676562 9 (P 0x85b68c7e7464) (B 0xbe8c86787464 24 (P 0x9c938b8985817b) (P 0x94a6a38d898376))),(B 0x867b777573 24 (P 0x76) (P 0x93))]

theorem checkHp1_p57_0_35 : checkKAll (57) (92) 0 35 (Nat.land 0x180400886102c205 (rangeMask 0 35)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_35 = true := by rfl

def hp1Cert_p57_0_39 : List CertTree :=
[(B 0x838075 29 (P 0x7a) (P 0x92857c)),(P 0x89858380),(P 0x858380),(P 0x83),(P 0x858380)]

theorem checkHp1_p57_0_39 : checkKAll (57) (96) 0 39 (Nat.land 0x180400886102c205 (rangeMask 0 39)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_39 = true := by rfl

def hp1Cert_p57_0_50 : List CertTree :=
[(B 0x716c6b6a68 14 (B 0x73 39 (P 0x92917e70) (B 0x7e70 15 (P 0x9291) (P 0x959291))) (P 0x957e73)),(B 0x776e6864625c5b565553 39 (P 0x75726c6754) (B 0 17 (P 0x8c867c7b7672716d67635a) (B 0x9586 24 (P 0xa08c847c766763) (P 0xa6a1a08caf939072)))),(B 0x917c7877736f6e 29 (P 0x8f7a) (P 0x89b18071)),(B 0x959380776e6b686564625c5b 29 (P 0x7e7c7a76745e) (B 0xb6a7a0928f 24 (P 0x94887f7461) (B 0x7b7674 17 (P 0x6d) (B 0 30 (X 0x7a70 LeafCert.inExtraK0) (X 0x7a70 LeafCert.inExtraK0))))),(P 0x867c7b77),(P 0x6c6362),(P 0x8f877e7c7a776f6e6b68),(B 0x837e7c7a777573 15 (P 0x8e80) (P 0x7f)),(B 0x93928c8a8584776e6b686564625c5b 30 (P 0x7066) (B 0xb875 24 (P 0x837f74) (P 0x7f7a74))),(P 0x8c7c7775726c68)]

theorem checkHp1_p57_0_50 : checkKAll (57) (107) 0 50 (Nat.land 0x180400886102c205 (rangeMask 0 50)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 50)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 50)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_50 = true := by rfl

def t_p57_0_59_0 : CertTree := (B 0xc66e685e5653 39 (P 0x757473716d6b67) (B 0 17 (B 0xbb867c7372716d6c645a 14 (P 0x8c) (P 0x6a)) (B 0xc1b8b08b8a867c6d64 35 (B 0x74 24 (P 0x836b) (P 0x766b)) (P 0x8574))))
theorem ct_p57_0_59_0 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 9 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_59_0 = true := by rfl
def t_p57_0_59_1 : CertTree := (B 0x7c786f6968 39 (P 0x939184837e7167) (B 0 9 (P 0x7fb893928c65) (B 0x6a65 17 (P 0x8d837e7371706d64) (B 0x86736d 24 (P 0x8d847a) (B 0 35 (P 0x7f) (B 0 15 (B 0x62 30 (B 0x7e 29 (X 0x8e8d70 LeafCert.inExtraK0) (X 0x7f7170 LeafCert.inExtraK0)) (B 0x8d7e 29 (X 0x8070 LeafCert.inExtraK0) (X 0x70 (LeafCert.neither [21] [(65,[(-8,-1)])] [65] [[(21,1),(35,1),(50,-1),(51,1),(65,2),(80,-1),(95,1)]] 0 1 [(-8,-1)])))) (B 0x62 30 (B 0x7e 29 (P 0x807f7170) (X 0x8f7f70 LeafCert.inExtraK0)) (P 0x8f8d807e))))))))
theorem ct_p57_0_59_1 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 14 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_59_1 = true := by rfl
def t_p57_0_59_2 : CertTree := (B 0xa49568625e5b 17 (P 0x867c72716d645a) (B 0x918b7c6d 39 (P 0x9285847571675d) (B 0 9 (B 0x8d8a6a5c 30 (B 0x888074 29 (P 0x71) (P 0x70)) (B 0x80 24 (B 0x8e8883 35 (P 0x85) (P 0x6b)) (P 0xa694))) (B 0x5c 24 (B 0x837b 35 (P 0x7a6b) (P 0x746b)) (B 0 35 (P 0x76746c61) (B 0x85846b61 29 (B 0 30 (X 0 LeafCert.inExtraK0) (X 0xab9d8f8d7e LeafCert.inExtraK0)) (B 0 30 (X 0x8f8d7f7e71 LeafCert.inExtraK0) (X 0xbaab8f8e8d LeafCert.inExtraK0))))))))
theorem ct_p57_0_59_2 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 15 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_59_2 = true := by rfl
def t_p57_0_59_3 : CertTree := (P 0x86807c7b7271)
theorem ct_p57_0_59_3 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 17 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_59_3 = true := by rfl
def t_p57_0_59_4 : CertTree := (P 0x7c766d6c6b6862)
theorem ct_p57_0_59_4 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 24 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_59_4 = true := by rfl
def t_p57_0_59_5 : CertTree := (P 0x807f7e74)
theorem ct_p57_0_59_5 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 29 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_59_5 = true := by rfl
def t_p57_0_59_6 : CertTree := (P 0x807f7e74)
theorem ct_p57_0_59_6 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 30 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_59_6 = true := by rfl
def t_p57_0_59_7 : CertTree := (P 0x7c766d6c6b6862)
theorem ct_p57_0_59_7 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 35 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_59_7 = true := by rfl
def t_p57_0_59_8 : CertTree := (P 0x807e7c7571)
theorem ct_p57_0_59_8 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 39 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_59_8 = true := by rfl
def t_p57_0_59_9 : CertTree := (B 0xc66e685e5b5653 17 (B 0x867c7b72716d6c645a 14 (P 0x91) (P 0x6a)) (B 0xcfb88b867c6d64 24 (P 0x8f71c9c1b188837b74) (B 0x7b 29 D (B 0 14 (P 0x8f886f6a) (B 0x886a61 15 (B 0x62 35 (P 0x766b) (B 0x6b 39 (P 0x67) (B 0 30 (X 0x7170 LeafCert.inExtraK0) (X 0x7170 LeafCert.inExtraK0)))) (P 0x948062))))))
theorem ct_p57_0_59_9 : checkOneKTree (57) (116) 0 59 0x80400886102c205 0x800000000000001 0x20190c32586004c908964224800 50 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_59_9 = true := by rfl
def hp1Cert_p57_0_59 : List CertTree := [t_p57_0_59_0,t_p57_0_59_1,t_p57_0_59_2,t_p57_0_59_3,t_p57_0_59_4,t_p57_0_59_5,t_p57_0_59_6,t_p57_0_59_7,t_p57_0_59_8,t_p57_0_59_9]

theorem checkHp1_p57_0_59 : checkKAll (57) (116) 0 59 (Nat.land 0x180400886102c205 (rangeMask 0 59)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_59 = true := by
  have hPc : (Nat.land 0x180400886102c205 (rangeMask 0 59)) = 0x80400886102c205 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) = 0x800000000000001 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (57))))) = 0x20190c32586004c908964224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p57_0_59
  refine checkKAll_of_dirs (cs1 := [t_p57_0_59_6,t_p57_0_59_7,t_p57_0_59_8,t_p57_0_59_9]) (aBits := [2,9,14,15,17,24,29]) (bBits := [30,35,39,50]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p57_0_59_0 ?_; refine checkKDirList_cons_tree ct_p57_0_59_1 ?_; refine checkKDirList_cons_tree ct_p57_0_59_2 ?_; refine checkKDirList_cons_tree ct_p57_0_59_3 ?_; refine checkKDirList_cons_tree ct_p57_0_59_4 ?_; refine checkKDirList_cons_tree ct_p57_0_59_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_p57_0_59_6 ?_; refine checkKDirList_cons_tree ct_p57_0_59_7 ?_; refine checkKDirList_cons_tree ct_p57_0_59_8 ?_; refine checkKDirList_cons_tree ct_p57_0_59_9 ?_; rfl

def t_p57_0_60_0 : CertTree := (B 0x716f6b68626160 15 (P 0x6a) (P 0x956a))
theorem ct_p57_0_60_0 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 2 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_60_0 = true := by rfl
def t_p57_0_60_1 : CertTree := (B 0x776864625d 30 D (B 0 17 (P 0x8c8a867c7b716f6c6b63) (B 0xb88b8a867c6c 39 D (P 0x85))))
theorem ct_p57_0_60_1 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 9 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_60_1 = true := by rfl
def t_p57_0_60_2 : CertTree := (B 0x837c776968656462 17 (P 0x6c63) (B 0xb386 24 (P 0x6a) (B 0 35 D (B 0 39 D (B 0 29 (B 0x71 15 (B 0x6f61 30 (X 0x8e LeafCert.inExtraK0) (X 0x8d7f LeafCert.inExtraK0)) (B 0x7f6f61 30 (X 0 LeafCert.inExtraK0) (X 0x7e LeafCert.inExtraK0))) (B 0x80716f 15 (B 0 30 (X 0x7f7e LeafCert.inExtraK0) (X 0x7f7e LeafCert.inExtraK0)) (P 0x61)))))))
theorem ct_p57_0_60_2 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 14 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_60_2 = true := by rfl
def t_p57_0_60_3 : CertTree := (B 0x80776968656462 24 (P 0x7f) (B 0x7a736c6a 17 (P 0x7f63) (B 0 35 (P 0x7f6b) (B 0 39 (P 0x7f) (B 0 29 (B 0x6f 30 (X 0x8f8d LeafCert.inExtraK0) (X 0x8d7f LeafCert.inExtraK0)) (B 0x6f 30 (X 0x8e LeafCert.inExtraK0) (X 0x7f LeafCert.inExtraK0)))))))
theorem ct_p57_0_60_3 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 15 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_60_3 = true := by rfl
def t_p57_0_60_4 : CertTree := (P 0x837c77716f)
theorem ct_p57_0_60_4 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 17 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_60_4 = true := by rfl
def t_p57_0_60_5 : CertTree := (P 0x7c7776736c)
theorem ct_p57_0_60_5 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 24 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_60_5 = true := by rfl
def t_p57_0_60_6 : CertTree := (P 0x7e78777371)
theorem ct_p57_0_60_6 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 29 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_0_60_6 = true := by rfl
def t_p57_0_60_7 : CertTree := (P 0x7574736c)
theorem ct_p57_0_60_7 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 35 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_60_7 = true := by rfl
def t_p57_0_60_8 : CertTree := (P 0x827c7771)
theorem ct_p57_0_60_8 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 39 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_60_8 = true := by rfl
def t_p57_0_60_9 : CertTree := (B 0x77686564625d 29 (P 0xa18f8b7c7a716b) (B 0x8f71 14 (P 0xa191897c7a786f6960) (B 0x6960 17 (P 0x867c7a6c6b63) (B 0x8a7c6c 35 (P 0x75) (B 0x9384 15 (B 0 24 D (B 0 39 D (B 0 30 (X 0x897f LeafCert.inExtraK0) (X 0x897a LeafCert.inExtraK0)))) (P 0x61))))))
theorem ct_p57_0_60_9 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 50 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_60_9 = true := by rfl
def t_p57_0_60_10 : CertTree := (B 0x685d5a5756 17 (B 0x8471cac9bc867c7b726c63 15 (P 0x816b) (P 0x9580)) (B 0x8b8a867c6c 39 (P 0x9594918584716f626160) (B 0 35 (P 0x95938571706fcac98475) (B 0 24 (P 0x97959384838276) (B 0 15 (B 0x9562 9 (B 0xc0745b 50 (P 0x84) (P 0x5c)) (B 0x6b5b 14 (B 0x6160 50 (P 0x7a5c) (B 0 29 (B 0x6f 30 (X 0 LeafCert.inExtraK0) (X 0 LeafCert.inExtraK0)) (B 0x6f 30 (X 0x8e71 LeafCert.inExtraK0) (X 0x7f7e LeafCert.inExtraK0)))) (B 0x6160 29 (B 0x7e6f 50 D (B 0 30 (X 0x80 LeafCert.inExtraK0) (X 0x807f LeafCert.inExtraK0))) (B 0x7e6f 30 (B 0x8071 50 (X 0x5c LeafCert.inExtraK0) (X 0x5c LeafCert.inExtraK0)) (B 0x8071 50 (X 0x5c LeafCert.inExtraK0) (X 0x5c LeafCert.inExtraK0)))))) (B 0x94c2956b62 50 (P 0x8984) (B 0 9 (P 0x5c5b) (B 0x5b 14 (B 0x6160 29 (B 0xac806f 30 (P 0x70) (P 0x70)) (B 0x807f6f 30 (X 0 (LeafCert.neither [21] [(65,[(-8,-1)])] [65] [[(21,-1),(35,-1),(51,1),(65,2),(66,1),(95,-1),(96,-1)]] 0 1 [(-8,-1)])) (X 0x71 LeafCert.inExtraK0))) (B 0x807f7e6160 29 (B 0x6f 30 (P 0x71) (X 0 LeafCert.inExtraK0)) (P 0x8d6f))))))))))
theorem ct_p57_0_60_10 : checkOneKTree (57) (117) 0 60 0x180400886102c205 0x1000000000000001 0x190c32586084c908964200000 59 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_0_60_10 = true := by rfl
def hp1Cert_p57_0_60 : List CertTree := [t_p57_0_60_0,t_p57_0_60_1,t_p57_0_60_2,t_p57_0_60_3,t_p57_0_60_4,t_p57_0_60_5,t_p57_0_60_6,t_p57_0_60_7,t_p57_0_60_8,t_p57_0_60_9,t_p57_0_60_10]

theorem checkHp1_p57_0_60 : checkKAll (57) (117) 0 60 (Nat.land 0x180400886102c205 (rangeMask 0 60)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_0_60 = true := by
  have hPc : (Nat.land 0x180400886102c205 (rangeMask 0 60)) = 0x180400886102c205 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) = 0x1000000000000001 := by rfl
  have hRem : (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (57))))) = 0x190c32586084c908964200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p57_0_60
  refine checkKAll_of_dirs (cs1 := [t_p57_0_60_7,t_p57_0_60_8,t_p57_0_60_9,t_p57_0_60_10]) (aBits := [2,9,14,15,17,24,29]) (bBits := [35,39,50,59]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p57_0_60_0 ?_; refine checkKDirList_cons_tree ct_p57_0_60_1 ?_; refine checkKDirList_cons_tree ct_p57_0_60_2 ?_; refine checkKDirList_cons_tree ct_p57_0_60_3 ?_; refine checkKDirList_cons_tree ct_p57_0_60_4 ?_; refine checkKDirList_cons_tree ct_p57_0_60_5 ?_; refine checkKDirList_cons_tree ct_p57_0_60_6 ?_; rfl
  · refine checkKDirList_cons_tree ct_p57_0_60_7 ?_; refine checkKDirList_cons_tree ct_p57_0_60_8 ?_; refine checkKDirList_cons_tree ct_p57_0_60_9 ?_; refine checkKDirList_cons_tree ct_p57_0_60_10 ?_; rfl

def hp0Cert_p57_0 : List (List CertTree) := [hp1Cert_p57_0_2,hp1Cert_p57_0_14,hp1Cert_p57_0_15,hp1Cert_p57_0_17,hp1Cert_p57_0_24,hp1Cert_p57_0_29,hp1Cert_p57_0_30,hp1Cert_p57_0_35,hp1Cert_p57_0_39,hp1Cert_p57_0_50,hp1Cert_p57_0_59,hp1Cert_p57_0_60]

theorem checkHp0_p57_0 : checkHp0Cert (57) 0x180400886102c205 0 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [2,9,14,15,17,24,29,30,35,39,50,59,60] hp0Cert_p57_0 = true := by
  unfold hp0Cert_p57_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_2 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_0_60 ?_
  rfl

def hp1Cert_p57_2_9 : List CertTree :=
[]

theorem checkHp1_p57_2_9 : checkKAll (57) (68) 2 9 (Nat.land 0x180400886102c205 (rangeMask 2 9)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_9 = true := by rfl

def hp1Cert_p57_2_14 : List CertTree :=
[(P 0x8f8e)]

theorem checkHp1_p57_2_14 : checkKAll (57) (73) 2 14 (Nat.land 0x180400886102c205 (rangeMask 2 14)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_14 = true := by rfl

def hp1Cert_p57_2_15 : List CertTree :=
[(P 0x8987858482)]

theorem checkHp1_p57_2_15 : checkKAll (57) (74) 2 15 (Nat.land 0x180400886102c205 (rangeMask 2 15)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_15 = true := by rfl

def hp1Cert_p57_2_17 : List CertTree :=
[(B 0x92918e8b86 9 (P 0x89) D)]

theorem checkHp1_p57_2_17 : checkKAll (57) (76) 2 17 (Nat.land 0x180400886102c205 (rangeMask 2 17)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_17 = true := by rfl

def hp1Cert_p57_2_24 : List CertTree :=
[(P 0x908f8c897a),(P 0x8a8778),(B 0x95847f 14 (P 0x9a928e877c) (B 0x92877e 9 (P 0x8b8a88) (X 0x8a888281 (LeafCert.inExtraNotLoss 0x40200108040020000 1 [])))),(B 0x9c93908986817e7d 14 (P 0x91) (B 0x88 15 (P 0x87) (K 0)))]

theorem checkHp1_p57_2_24 : checkKAll (57) (83) 2 24 (Nat.land 0x180400886102c205 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_24 = true := by rfl

def hp1Cert_p57_2_29 : List CertTree :=
[(B 0x938f8c8983817e7c7b7a7473 14 D (P 0x85)),(P 0x8b858382817f7e7c7b7a76),(B 0x858382817f7e7b 14 D (X 0x7c (LeafCert.inLossNotExtra [17] [(44,[(28,-1)])] [44] [[(17,1),(30,1),(44,2),(57,1),(71,1)]]))),(P 0x8e858382817f7e7c7b7a76),(B 0x9384b8b5837d72716f6d 14 D (B 0x857e 17 D (B 0x7c 9 D (B 0x81 15 (X 0x7b7a (LeafCert.inLossNotExtra [17] [(44,[(20,1)])] [44] [[(17,1),(30,1),(39,1),(44,2),(57,1),(66,1),(71,1)]])) (X 0x7b7a (LeafCert.inLossNotExtra [17] [(44,[(20,1)])] [44] [[(17,1),(39,1),(44,2),(66,1),(71,1)]]))))))]

theorem checkHp1_p57_2_29 : checkKAll (57) (88) 2 29 (Nat.land 0x180400886102c205 (rangeMask 2 29)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_29 = true := by rfl

def hp1Cert_p57_2_30 : List CertTree :=
[(P 0x8d8c89857a75),(P 0xa0928e7c),(B 0xa2938475 14 (P 0x8b87857c78) (P 0xa994918d87857e78)),(B 0x7570 9 (P 0x7473) (P 0x898573))]

theorem checkHp1_p57_2_30 : checkKAll (57) (89) 2 30 (Nat.land 0x180400886102c205 (rangeMask 2 30)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_30 = true := by rfl

def hp1Cert_p57_2_35 : List CertTree :=
[(B 0x746e6d6c 24 (P 0x6f) (B 0x9089817e7b7a 17 (P 0x7673) (B 0x827d73 14 D (B 0x70 15 (P 0x71) (X 0 (LeafCert.inLossNotExtra [14] [(47,[(19,-1)])] [47] [[(14,1),(21,1),(47,2),(54,1),(80,1)]])))))),(P 0x7c),(B 0x928f8281807e7d7b 17 D (K 0x76)),(B 0x938c7d 14 (P 0x7c) (B 0x9089827e73 17 D (B 0x76 15 (K 0x7b74) (K 0x7b74)))),(B 0x6d6c 14 D (B 0x70 9 (P 0x8583817e7c7b746e6b) (B 0x8e89b88b857e6b 17 D (B 0x76 15 (B 0x7b74 24 (X 0x7d72 (LeafCert.inLossNotExtra [17] [(44,[(9,1)])] [44] [[(17,1),(30,1),(39,1),(44,2),(50,1),(57,1),(66,1),(71,1),(77,1)]])) (X 0x7d72 (LeafCert.inLossNotExtra [17] [(44,[(9,1)])] [44] [[(17,1),(30,1),(44,2),(50,1),(57,1),(71,1),(77,1)]]))) (B 0x7b74 24 (X 0x7d72 (LeafCert.inLossNotExtra [17] [(44,[(9,1)])] [44] [[(17,1),(39,1),(44,2),(50,1),(66,1),(71,1),(77,1)]])) D))))),(B 0x70 24 (B 0x937d72 29 (P 0x836d) (P 0x836d)) (P 0x837e7d72))]

theorem checkHp1_p57_2_35 : checkKAll (57) (94) 2 35 (Nat.land 0x180400886102c205 (rangeMask 2 35)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_35 = true := by rfl

def hp1Cert_p57_2_39 : List CertTree :=
[(P 0x7a716e6b),(B 0x93918785847c787573 15 (P 0x7f) (P 0x8b8a)),(B 0x8e8b8582807e7b777574706f6d 17 D (B 0x8a 24 D (K 0x72))),(P 0x89888584827e7b76757372706f6d),(B 0x928f8582b8b6b58c716d 14 D (B 0 17 D (B 0x7c 24 D (B 0x72 15 (X 0x7b70 (LeafCert.inLossNotExtra [17] [(44,[(5,1)])] [44] [[(17,1),(30,1),(44,2),(54,1),(57,1),(71,1),(81,1)]])) D)))),(B 0x75 15 (P 0x7f7470) (B 0x897370 24 (B 0xa69d9384 14 (B 0xad87 17 (P 0x94) (P 0x81)) (P 0x91877e)) D)),(B 0x6b 9 (P 0x847473726e6a) (B 0x8c6a 24 (P 0x747372) (B 0x93 15 (B 0x84bb818074 17 D (B 0x857b72 14 (P 0x7c6f) (B 0x6f 30 D (B 0 29 (X 0x6d (LeafCert.inLossNotExtra [17] [(44,[(5,1)])] [44] [[(17,1),(30,1),(44,2),(50,1),(54,1),(57,1),(71,1),(77,1),(81,1)]])) (K 0x7e6d))))) D)))]

theorem checkHp1_p57_2_39 : checkKAll (57) (98) 2 39 (Nat.land 0x180400886102c205 (rangeMask 2 39)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_39 = true := by rfl

def t_p57_2_50_0 : CertTree := (B 0x6e6d65635f5e5d 39 (P 0x7e7d7b60) (B 0x936c67 14 (P 0x908c807f7e7a) (B 0x61 30 (P 0x8d8c877e7b7a7369) (B 0x7b 15 (P 0x807d747362) (B 0x91 29 (P 0x817d7c7a736a) (B 0 24 (B 0x8c817e7a736f 17 (B 0 35 (K 0) (P 0x76)) (P 0x8f)) (B 0x9c90817e7a 17 (B 0x8d 35 (X 0x7664 LeafCert.inExtraK0) (X 0x7664 LeafCert.inExtraK0)) (P 0x7d))))))))
theorem ct_p57_2_50_0 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 9 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_2_50_0 = true := by rfl
def t_p57_2_50_1 : CertTree := (B 0x706a 29 (P 0x88b07f7d7c7a) (P 0x8badab8e7f7c7a))
theorem ct_p57_2_50_1 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 14 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_2_50_1 = true := by rfl
def t_p57_2_50_2 : CertTree := (B 0x92807e77716a 17 D (B 0xb0aa8a 35 D (B 0x67 30 D (B 0 24 (B 0x726e 29 (X 0x6d (LeafCert.inLossNotExtra [17] [(44,[(-6,1)])] [44] [[(17,1),(30,1),(39,1),(44,2),(57,1),(65,1),(66,1),(71,1),(92,1)]])) (K 0x736d)) (B 0x726e 29 (X 0x6d (LeafCert.inLossNotExtra [17] [(44,[(-6,1)])] [44] [[(17,1),(30,1),(44,2),(57,1),(65,1),(71,1),(92,1)]])) (K 0x736d))))))
theorem ct_p57_2_50_2 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 15 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_2_50_2 = true := by rfl
def t_p57_2_50_3 : CertTree := (B 0x85726e6d6c6765 24 (B 0x897d7a766b 30 (P 0x78) (B 0x7b 29 D (K 0))) D)
theorem ct_p57_2_50_3 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 17 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_2_50_3 = true := by rfl
def t_p57_2_50_4 : CertTree := (B 0x807e7b7a72 17 (P 0x8c897d) (X 0x897d7673 (LeafCert.neither [17,29] [] [17,29] [[(17,1),(39,1),(44,1),(65,1),(66,1),(92,1)],[(29,1),(32,1),(51,1),(54,1),(77,1),(80,1)]] 0x100120060048108120020000 1 [])))
theorem ct_p57_2_50_4 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 24 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_2_50_4 = true := by rfl
def t_p57_2_50_5 : CertTree := (B 0x8b7f7e7b7a706d6c 24 (B 0x89726e 17 D (X 0x7c (LeafCert.inLossNotExtra [17] [(44,[(-6,1)])] [44] [[(17,1),(39,1),(44,2),(65,1),(66,1),(71,1),(92,1)]]))) D)
theorem ct_p57_2_50_5 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 29 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_2_50_5 = true := by rfl
def t_p57_2_50_6 : CertTree := (P 0x837e74)
theorem ct_p57_2_50_6 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 30 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_2_50_6 = true := by rfl
def t_p57_2_50_7 : CertTree := (B 0x8c726e6d6c6765 24 (P 0x7e7d7a766b) D)
theorem ct_p57_2_50_7 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 35 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_2_50_7 = true := by rfl
def t_p57_2_50_8 : CertTree := (B 0x756a 35 (B 0x938c7a 15 (P 0x74) (B 0x80 14 (P 0x7f) (B 0x73 24 (B 0x90 17 (B 0 29 (P 0x7c) (B 0 30 (P 0x7b) (K 0))) (P 0x76)) D))) (B 0xb5ae938c 17 D (B 0x8167 14 (P 0x7c6f) (B 0x6f64 24 D (B 0x72 15 (B 0x7b65 30 D (B 0 29 (X 0x6d (LeafCert.inLossNotExtra [17] [(44,[(-6,1)])] [44] [[(17,1),(30,1),(44,2),(54,1),(57,1),(65,1),(71,1),(81,1),(92,1)]])) (K 0x736d))) D)))))
theorem ct_p57_2_50_8 : checkOneKTree (57) (109) 2 50 0x400886102c204 0x4000000000004 0x90c325860248908964224000 39 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_2_50_8 = true := by rfl
def hp1Cert_p57_2_50 : List CertTree := [t_p57_2_50_0,t_p57_2_50_1,t_p57_2_50_2,t_p57_2_50_3,t_p57_2_50_4,t_p57_2_50_5,t_p57_2_50_6,t_p57_2_50_7,t_p57_2_50_8]

theorem checkHp1_p57_2_50 : checkKAll (57) (109) 2 50 (Nat.land 0x180400886102c205 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_50 = true := by
  have hPc : (Nat.land 0x180400886102c205 (rangeMask 2 50)) = 0x400886102c204 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) = 0x4000000000004 := by rfl
  have hRem : (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (57))))) = 0x90c325860248908964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p57_2_50
  refine checkKAll_of_dirs (cs1 := [t_p57_2_50_5,t_p57_2_50_6,t_p57_2_50_7,t_p57_2_50_8]) (aBits := [9,14,15,17,24]) (bBits := [29,30,35,39]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p57_2_50_0 ?_; refine checkKDirList_cons_tree ct_p57_2_50_1 ?_; refine checkKDirList_cons_tree ct_p57_2_50_2 ?_; refine checkKDirList_cons_tree ct_p57_2_50_3 ?_; refine checkKDirList_cons_tree ct_p57_2_50_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_p57_2_50_5 ?_; refine checkKDirList_cons_tree ct_p57_2_50_6 ?_; refine checkKDirList_cons_tree ct_p57_2_50_7 ?_; refine checkKDirList_cons_tree ct_p57_2_50_8 ?_; rfl

def hp1Cert_p57_2_60 : List CertTree :=
[(B 0x6d635f5e5d5b54 15 (P 0x71706f6b6a58) (B 0 29 (P 0x7e7c7a706f6b6a66) (B 0 14 (P 0x927a78706f6b6a69) (B 0x57 30 (P 0xad878683787169) (B 0x7169 39 (P 0x7e7a7572706e60) (B 0x7060 24 (P 0x9082817a6f6b61) (B 0xad908a827a6f 50 (B 0x8f6e55 17 (B 0x5a 35 (X 0x7664 LeafCert.inExtraK0) (X 0x6c64 LeafCert.inExtraK0)) (P 0x7b5a)) (B 0x55 17 (P 0x765a) (B 0x94735a 35 (X 0x64 (LeafCert.inLossNotExtra [14] [(47,[(-13,1)])] [47] [[(14,1),(21,1),(47,2),(54,1),(72,1),(80,1),(105,1)]])) (K 0x6c64)))))))))),(B 0x706f 15 (P 0x77716a) (B 0x6a 29 (P 0x837c78) (B 0x927f78 30 D (P 0x8b8a7b)))),(P 0x7771706f6d65635e5d5b),(B 0x6d635e5d5b 30 (P 0x7e7b78726967) (B 0x918a7b6967 39 (P 0x7f75727060) (P 0xb5a39e8f82727060))),(P 0x817a),(P 0x8380767372706f6d6c6a69),(B 0x8d8c7e7d767372706f6d 29 (P 0x66) (B 0x826a 30 (P 0x6967) (X 0x67 (LeafCert.inLossNotExtra [14] [(47,[(-13,1)])] [47] [[(14,1),(47,2),(72,1),(80,1),(105,1)]])))),(P 0x7f7572706d63),(B 0x6d635e5d5b 15 (P 0x74706e6a6258) (B 0x6e58 29 (P 0x807d7c706a66) (B 0x6a 14 (P 0x8b807f787069) (B 0x7f57 30 (P 0x807d716967) (B 0x88ae8f8aab876967 39 (P 0x60) (B 0x70 17 (B 0x5a 24 (P 0x61) (B 0 35 (X 0x7664 LeafCert.inExtraK0) (X 0x6c64 LeafCert.inExtraK0))) (P 0x7b5a)))))))]

theorem checkHp1_p57_2_60 : checkKAll (57) (119) 2 60 (Nat.land 0x180400886102c205 (rangeMask 2 60)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_2_60 = true := by rfl

def hp0Cert_p57_2 : List (List CertTree) := [hp1Cert_p57_2_9,hp1Cert_p57_2_14,hp1Cert_p57_2_15,hp1Cert_p57_2_17,hp1Cert_p57_2_24,hp1Cert_p57_2_29,hp1Cert_p57_2_30,hp1Cert_p57_2_35,hp1Cert_p57_2_39,hp1Cert_p57_2_50,hp1Cert_p57_2_60]

theorem checkHp0_p57_2 : checkHp0Cert (57) 0x180400886102c205 2 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [9,14,15,17,24,29,30,35,39,50,59,60] hp0Cert_p57_2 = true := by
  unfold hp0Cert_p57_2
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_50 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_2_60 ?_
  rfl

def hp1Cert_p57_9_14 : List CertTree :=
[]

theorem checkHp1_p57_9_14 : checkKAll (57) (80) 9 14 (Nat.land 0x180400886102c205 (rangeMask 9 14)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_14 = true := by rfl

def hp1Cert_p57_9_15 : List CertTree :=
[(P 0x93918f8d8c8a)]

theorem checkHp1_p57_9_15 : checkKAll (57) (81) 9 15 (Nat.land 0x180400886102c205 (rangeMask 9 15)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_15 = true := by rfl

def hp1Cert_p57_9_17 : List CertTree :=
[(P 0x8d8c8a8987866f6e)]

theorem checkHp1_p57_9_17 : checkKAll (57) (83) 9 17 (Nat.land 0x180400886102c205 (rangeMask 9 17)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_17 = true := by rfl

def hp1Cert_p57_9_24 : List CertTree :=
[(P 0x92)]

theorem checkHp1_p57_9_24 : checkKAll (57) (90) 9 24 (Nat.land 0x180400886102c205 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (90) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_24 = true := by rfl

def hp1Cert_p57_9_29 : List CertTree :=
[(P 0x93928c8a8987837c7a),(B 0x958c8b83 14 (P 0x85) (P 0x948f8e89)),(P 0x868583),(P 0x84837b7a)]

theorem checkHp1_p57_9_29 : checkKAll (57) (95) 9 29 (Nat.land 0x180400886102c205 (rangeMask 9 29)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_29 = true := by rfl

def hp1Cert_p57_9_30 : List CertTree :=
[(P 0x928c89),(P 0x918c89),(P 0x8c),(P 0x8e8c89)]

theorem checkHp1_p57_9_30 : checkKAll (57) (96) 9 30 (Nat.land 0x180400886102c205 (rangeMask 9 30)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_30 = true := by rfl

def hp1Cert_p57_9_35 : List CertTree :=
[(B 0x8c7874 24 (P 0x7b7a) (B 0x89807a 17 (P 0x857d73) (B 0x91908d87827d73 29 (P 0x8576) (B 0x76 15 (P 0x71) (K 0))))),(B 0x928c84807d7a7774716e6b676564 14 (P 0x897f78766f) (P 0x97958e7875)),(B 0x8c7d74 14 (P 0x78) (P 0x857b)),(P 0x817e7d),(B 0x8c7e74716e6b6764 14 (P 0x898685837f7b786f) (B 0x88b0aeab958e8b87857870 17 (P 0x7c) (P 0x9482))),(P 0x7574)]

theorem checkHp1_p57_9_35 : checkKAll (57) (101) 9 35 (Nat.land 0x180400886102c205 (rangeMask 9 35)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_35 = true := by rfl

def hp1Cert_p57_9_39 : List CertTree :=
[]

theorem checkHp1_p57_9_39 : checkKAll (57) (105) 9 39 (Nat.land 0x180400886102c205 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_39 = true := by rfl

def hp1Cert_p57_9_50 : List CertTree :=
[(B 0x6e6965 39 (P 0x75706f6c67) (B 0xc1936f67 15 (P 0x7462) (B 0 30 (B 0x87807f7a7875 17 (P 0x8c8a76) (P 0x8a8576)) (B 0x8a8778 29 (P 0x928e837f71) (B 0x92807f71 24 (P 0x7b7a) (B 0x8f7a 17 (B 0x9464 35 (X 0x6b LeafCert.inExtraK0) (X 0x6b LeafCert.inExtraK0)) (P 0x7d64))))))),(B 0xb7ab8677716e6b6564625f5c5b 39 (P 0x856f5d) (B 0xc193 17 (P 0x887c76) (B 0x8576b6a78d73 24 (B 0xb191 29 (P 0x95) (B 0 30 (B 0 35 (K 0) (P 0x7d)) (P 0x82))) (P 0xa391)))),(B 0x746e6d6c6a65 39 (P 0x6f67) (B 0x7b7267 24 (P 0x9f908d807e) (B 0x908d7a 30 (P 0x8c8a8078) (B 0x8f8a80 29 D (B 0 35 (X 0x76736b LeafCert.inExtraK0) (X 0x76736b LeafCert.inExtraK0)))))),(P 0xa8a68d8c7e7d76746e6c6b6a6564),(B 0xb88d8c7e7d76746e6c6b6a6564 29 (P 0x7f7a) (P 0x857f)),(P 0x726f6e6a)]

theorem checkHp1_p57_9_50 : checkKAll (57) (116) 9 50 (Nat.land 0x180400886102c205 (rangeMask 9 50)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_50 = true := by rfl

def hp1Cert_p57_9_59 : List CertTree :=
[(B 0x786f69 30 (P 0xb4878670) (B 0x8a87 15 (P 0x95928077706b62) (B 0x8cbd9271 50 (P 0x938e8d886a65) (B 0x8d6a65 17 (P 0x64) (B 0 35 D (B 0 39 (P 0x75) (B 0 24 (P 0x846b) (P 0x93896b)))))))),(B 0x776b6562 17 (P 0x7c737271706d63) (B 0x6d 30 (B 0xbaab918d8b878678 29 D (P 0x82)) (B 0x8770 29 (B 0x957f7471 35 (B 0x8c 24 D (B 0 39 (B 0 50 D (K 0)) (P 0x7e))) (P 0x82)) (P 0x918bbaaba995)))),(B 0x8d7c77737271706c6a 29 D (P 0x8c8b)),(B 0x776e6d6b 30 (P 0x82807a787170) (B 0x8d868071 35 (P 0x7d7a76) (B 0xa39485 39 (P 0x938984) (P 0x9d9389)))),(P 0x7f7e7a7773),(P 0x8f89878678777471),(P 0x7675),(P 0x7f7e7a7773),(B 0xc1b895776e6d 30 (B 0x8671 29 (B 0x7d7a74 24 D (B 0 35 (P 0x82) (B 0 39 (K 0) (P 0x7e)))) (P 0x8b87)) (B 0xaea0918671 29 D (B 0x9488 35 (P 0x76) (P 0x8e85))))]

theorem checkHp1_p57_9_59 : checkKAll (57) (125) 9 59 (Nat.land 0x180400886102c205 (rangeMask 9 59)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 59)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 59)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_59 = true := by rfl

def hp1Cert_p57_9_60 : List CertTree :=
[(B 0x69605f5d5b 30 (P 0x807a756a65) (B 0 15 (P 0x928c8a87867f7471706f6b6a6158) (B 0 29 (P 0x8e8d7ebfb3aba195928783716b66) (B 0x8abdab92877871 39 (P 0x6765) (B 0x6f 17 (B 0x887f6a65635a 50 (B 0x645c 24 (P 0x61) (B 0x94 35 (X 0x6b LeafCert.inExtraK0) (X 0x6b LeafCert.inExtraK0))) (P 0x7d645c)) (B 0x7e645a 50 (P 0x89887d655c) (B 0x88c18e655c 24 (P 0x61) (B 0 35 (K 0x6c6b) (K 0x6c6b))))))))),(B 0x867471706f6b 17 (P 0x726c) (P 0x918b8a80766c)),(B 0x746a696563605f5d5b 24 (P 0x907b7a706f61) (B 0x90 50 (B 0x7b6e645c 39 (P 0x6f) (B 0x7a 30 (P 0x67) (B 0x8a80 29 (P 0x7673) (B 0x947d78 35 (X 0x6b LeafCert.inExtraK0) (X 0x6b LeafCert.inExtraK0))))) (P 0xae8f7b7a766e645c))),(P 0x85807a7674),(P 0xad87807a78767371),(B 0x8c7d7a7876757473716f6e6c 30 (P 0x8070) (K 0x70)),(B 0xb8ae8a80c0bfbab57b6e696564605f5d 24 (P 0x6a) (P 0x93847e6a)),(B 0x5f5d 30 (P 0x847e76) (B 0 39 (P 0x847e76) (B 0 17 (P 0x93bc7c7b77726c63) (B 0x866c64 35 (P 0xaea9a6a1a08c8475) (B 0 15 (B 0x8b84776b62 14 (P 0x89858071706f6a69) (P 0x91858071706f6a69)) (B 0x8f8d73c2958b877771 24 D (P 0x6b)))))))]

theorem checkHp1_p57_9_60 : checkKAll (57) (126) 9 60 (Nat.land 0x180400886102c205 (rangeMask 9 60)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (peelOutside (126) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_9_60 = true := by rfl

def hp0Cert_p57_9 : List (List CertTree) := [hp1Cert_p57_9_14,hp1Cert_p57_9_15,hp1Cert_p57_9_17,hp1Cert_p57_9_24,hp1Cert_p57_9_29,hp1Cert_p57_9_30,hp1Cert_p57_9_35,hp1Cert_p57_9_39,hp1Cert_p57_9_50,hp1Cert_p57_9_59,hp1Cert_p57_9_60]

theorem checkHp0_p57_9 : checkHp0Cert (57) 0x180400886102c205 9 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [14,15,17,24,29,30,35,39,50,59,60] hp0Cert_p57_9 = true := by
  unfold hp0Cert_p57_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_9_60 ?_
  rfl

def hp1Cert_p57_14_15 : List CertTree :=
[]

theorem checkHp1_p57_14_15 : checkKAll (57) (86) 14 15 (Nat.land 0x180400886102c205 (rangeMask 14 15)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_15 = true := by rfl

def hp1Cert_p57_14_17 : List CertTree :=
[(P 0x898887)]

theorem checkHp1_p57_14_17 : checkKAll (57) (88) 14 17 (Nat.land 0x180400886102c205 (rangeMask 14 17)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 17)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 17)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_17 = true := by rfl

def hp1Cert_p57_14_24 : List CertTree :=
[(P 0x8f89878480),(P 0x918b8a8887858482)]

theorem checkHp1_p57_14_24 : checkKAll (57) (95) 14 24 (Nat.land 0x180400886102c205 (rangeMask 14 24)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_24 = true := by rfl

def hp1Cert_p57_14_29 : List CertTree :=
[(P 0x6d6967)]

theorem checkHp1_p57_14_29 : checkKAll (57) (100) 14 29 (Nat.land 0x180400886102c205 (rangeMask 14 29)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_29 = true := by rfl

def hp1Cert_p57_14_30 : List CertTree :=
[(P 0x8e8062),(B 0x857b7875 15 (P 0x8f8b74) (B 0x9d95928b87837f 24 (X 0x93908d LeafCert.inExtraK0) D)),(P 0x949392908a898584827a7872706c6a),(B 0x8ebbacaba19592878685837c7b787574716f 24 (P 0x84) D)]

theorem checkHp1_p57_14_30 : checkKAll (57) (101) 14 30 (Nat.land 0x180400886102c205 (rangeMask 14 30)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 30)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 30)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_30 = true := by rfl

def hp1Cert_p57_14_35 : List CertTree :=
[(B 0x928c898077 17 (P 0x8b8aa68676) (B 0x868576 29 D (B 0x8f8782 24 (P 0x7d) (P 0x887e)))),(B 0x928c74 24 (P 0x8f897d7a) D),(P 0x928f8a8988878582807f7e6c),(P 0x8e8d8b8a8887827f7e7d7c786d69),(P 0xa894928f8c8a89857f7b)]

theorem checkHp1_p57_14_35 : checkKAll (57) (106) 14 35 (Nat.land 0x180400886102c205 (rangeMask 14 35)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_35 = true := by rfl

def hp1Cert_p57_14_39 : List CertTree :=
[(B 0x80777571 35 (B 0x8c898473 29 D (B 0x928b8782 17 (P 0x72) (P 0x8685))) (P 0x898473)),(B 0x8675 24 (B 0x9084 29 (P 0x8d8b88) (P 0x918f8d8b)) D),(P 0x8a666463),(P 0x918b8a8584817f),(P 0x8c8b8a8584817674)]

theorem checkHp1_p57_14_39 : checkKAll (57) (110) 14 39 (Nat.land 0x180400886102c205 (rangeMask 14 39)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_39 = true := by rfl

def hp1Cert_p57_14_50 : List CertTree :=
[(B 0x8077716b6a69 29 D (B 0x927a 24 (P 0x906e) (B 0x896e 17 (P 0x8167) (P 0xada4958a8567)))),(B 0x6d6967655c5a55524f 24 (P 0xa09089807f7a706e6b6a53) D),(P 0x928f8985807f7a7670bfb0aaa190846e6a69656460)]

theorem checkHp1_p57_14_50 : checkKAll (57) (121) 14 50 (Nat.land 0x180400886102c205 (rangeMask 14 50)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_50 = true := by rfl

def hp1Cert_p57_14_59 : List CertTree :=
[(B 0x8a877e7774 30 (B 0x80 17 (P 0x73) (B 0 29 (P 0x7f) (B 0 39 (P 0x84) (B 0 24 (P 0x93) (B 0 35 (P 0x85) (B 0 50 D (K 0))))))) (P 0x8d80)),(B 0x787771706f6765 24 (P 0x919074) D),(P 0xbfb08a81787774736d6a696564605c5b5755),(B 0x7877736f6e6d696564605b57 24 (P 0xa190847d7453) D)]

theorem checkHp1_p57_14_59 : checkKAll (57) (130) 14 59 (Nat.land 0x180400886102c205 (rangeMask 14 59)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_59 = true := by rfl

def t_p57_14_60_0 : CertTree := (B 0x807877767473716b62 29 (B 0x7e 17 (P 0x72) (B 0 24 D (B 0 30 (P 0x7f) (B 0 39 (P 0x85) (B 0 35 (P 0x84) (B 0 50 D (K 0))))))) (P 0x8f7e))
theorem ct_p57_14_60_0 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 15 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_14_60_0 = true := by rfl
def t_p57_14_60_1 : CertTree := (B 0x726963605d5a57 15 (P 0x77746d5c5b56) (B 0x6a5b58 30 (P 0x8a83817e7b7876747167) (B 0x67 29 (P 0x8b8a877b706f) (B 0x928e8a877f78 39 (P 0x91817b706f) (B 0x81 35 (B 0xbfbba3918c89 50 (B 0x64 24 (P 0x61) (X 0 LeafCert.inExtraK0)) (P 0x8564)) (B 0x9e9b9188706c 50 (B 0x64 24 (P 0x61) (X 0 LeafCert.inExtraK0)) (P 0x8564)))))))
theorem ct_p57_14_60_1 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 17 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_14_60_1 = true := by rfl
def t_p57_14_60_2 : CertTree := (P 0xb7b5a1907d7b6e6964)
theorem ct_p57_14_60_2 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 24 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_14_60_2 = true := by rfl
def t_p57_14_60_3 : CertTree := (B 0xa8928a6c696664 15 (B 0x957877 30 (B 0 24 (B 0x8d7f7e6f 39 (P 0x8e7a) (P 0x857a)) (B 0 35 (B 0x8e8d7f766f 39 (X 0 (LeafCert.neitherK0 [(50,[(7,-1),(26,-1)])])) (P 0x84)) (B 0 39 (P 0x847f67) (X 0 (LeafCert.inExtraNotLoss 0x100010004000c000800000000 2 [(-10,-3),(5,2),(6,-1)]))))) (P 0xbb8e8d807f7162)) (B 0 30 (B 0xacab9d8f8786787662 24 D (B 0 35 (P 0x93) (B 0 39 (P 0x84) (X 0 LeafCert.both)))) (B 0xbbb3958e877671 35 (P 0xac9c91) (B 0 24 (B 0x887f 39 (K 0) (P 0x7e)) (B 0x7fada68f 39 D (X 0 (LeafCert.inLossNotExtra [35] [(50,[(-10,1)])] [50] [[(35,1),(50,2),(65,1),(81,1),(96,1)]])))))))
theorem ct_p57_14_60_3 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 29 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_14_60_3 = true := by rfl
def t_p57_14_60_4 : CertTree := (B 0xa9a59583787673 15 (P 0x71) (B 0x8f8e8d80 24 D (B 0 35 D (B 0 39 D (K 0)))))
theorem ct_p57_14_60_4 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 30 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_14_60_4 = true := by rfl
def t_p57_14_60_5 : CertTree := (B 0x91a08c8a8785786f 15 (P 0x80) (B 0xad93847f70 24 (P 0x76) (K 0)))
theorem ct_p57_14_60_5 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 35 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) false t_p57_14_60_5 = true := by rfl
def t_p57_14_60_6 : CertTree := (P 0x94938c858481786f)
theorem ct_p57_14_60_6 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 39 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_14_60_6 = true := by rfl
def t_p57_14_60_7 : CertTree := (B 0x91b3a98a76bfb87d7b6e6964 29 D (P 0x846f))
theorem ct_p57_14_60_7 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 50 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_14_60_7 = true := by rfl
def t_p57_14_60_8 : CertTree := (B 0x8a87bfb395776965 17 (P 0x727163) (B 0x8b64 24 (P 0x6b) (B 0 35 (P 0x8571) (B 0 50 (P 0x846a) (B 0x6a 39 (P 0x8471) (B 0 30 (B 0x8071 29 (X 0xad8e7f (LeafCert.inLossNotExtra [35] [(50,[(-10,1)])] [50] [[(35,1),(50,2),(51,1),(65,1),(66,1),(80,1),(81,1),(95,1),(96,1)]])) (X 0x706f (LeafCert.inExtraNotLoss 0x180030004000c000800000000 1 [(5,1)]))) (B 0x8f8d8071 29 (X 0x7e (LeafCert.inLossNotExtra [35] [(50,[(-10,1)])] [50] [[(35,1),(50,2),(65,1),(80,1),(81,1),(95,1),(96,1)]])) (K 0x7e6f))))))))
theorem ct_p57_14_60_8 : checkOneKTree (57) (131) 14 60 0x180400886102c000 0x1000000000004000 0x4a0190c325060a4c908964200000 59 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) true t_p57_14_60_8 = true := by rfl
def hp1Cert_p57_14_60 : List CertTree := [t_p57_14_60_0,t_p57_14_60_1,t_p57_14_60_2,t_p57_14_60_3,t_p57_14_60_4,t_p57_14_60_5,t_p57_14_60_6,t_p57_14_60_7,t_p57_14_60_8]

theorem checkHp1_p57_14_60 : checkKAll (57) (131) 14 60 (Nat.land 0x180400886102c205 (rangeMask 14 60)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_14_60 = true := by
  have hPc : (Nat.land 0x180400886102c205 (rangeMask 14 60)) = 0x180400886102c000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) = 0x1000000000004000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (57))))) = 0x4a0190c325060a4c908964200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p57_14_60
  refine checkKAll_of_dirs (cs1 := [t_p57_14_60_6,t_p57_14_60_7,t_p57_14_60_8]) (aBits := [15,17,24,29,30,35]) (bBits := [39,50,59]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p57_14_60_0 ?_; refine checkKDirList_cons_tree ct_p57_14_60_1 ?_; refine checkKDirList_cons_tree ct_p57_14_60_2 ?_; refine checkKDirList_cons_tree ct_p57_14_60_3 ?_; refine checkKDirList_cons_tree ct_p57_14_60_4 ?_; refine checkKDirList_cons_tree ct_p57_14_60_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_p57_14_60_6 ?_; refine checkKDirList_cons_tree ct_p57_14_60_7 ?_; refine checkKDirList_cons_tree ct_p57_14_60_8 ?_; rfl

def hp0Cert_p57_14 : List (List CertTree) := [hp1Cert_p57_14_15,hp1Cert_p57_14_17,hp1Cert_p57_14_24,hp1Cert_p57_14_29,hp1Cert_p57_14_30,hp1Cert_p57_14_35,hp1Cert_p57_14_39,hp1Cert_p57_14_50,hp1Cert_p57_14_59,hp1Cert_p57_14_60]

theorem checkHp0_p57_14 : checkHp0Cert (57) 0x180400886102c205 14 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [15,17,24,29,30,35,39,50,59,60] hp0Cert_p57_14 = true := by
  unfold hp0Cert_p57_14
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_14_60 ?_
  rfl

def hp1Cert_p57_15_17 : List CertTree :=
[]

theorem checkHp1_p57_15_17 : checkKAll (57) (89) 15 17 (Nat.land 0x180400886102c205 (rangeMask 15 17)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_17 = true := by rfl

def hp1Cert_p57_15_24 : List CertTree :=
[(K 0x908f8e8d8b8a888684)]

theorem checkHp1_p57_15_24 : checkKAll (57) (96) 15 24 (Nat.land 0x180400886102c205 (rangeMask 15 24)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_24 = true := by rfl

def hp1Cert_p57_15_29 : List CertTree :=
[(B 0xa095928e8a8680 24 (K 0x908d837f) (K 0x908d837f)),(K 0x93908e8d8b88868483807b77)]

theorem checkHp1_p57_15_29 : checkKAll (57) (101) 15 29 (Nat.land 0x180400886102c205 (rangeMask 15 29)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_29 = true := by rfl

def hp1Cert_p57_15_30 : List CertTree :=
[(B 0xa195928e8786807f7e7b777574 17 (P 0x72) (B 0x8882 24 D (X 0 (LeafCert.neither [21] [(51,[(22,1)])] [51] [[(21,-1),(35,-1),(50,1),(51,2),(65,1),(80,-1),(81,-1)]] 0 1 [(22,1)]))))]

theorem checkHp1_p57_15_30 : checkKAll (57) (102) 15 30 (Nat.land 0x180400886102c205 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (102) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_30 = true := by rfl

def hp1Cert_p57_15_35 : List CertTree :=
[(B 0x908b8a868580 30 D (B 0 24 (B 0x8f7f7d 29 (K 0x827a) (K 0x827a)) (B 0x8f7f7d 29 (K 0x827a) (K 0x827a)))),(K 0x918b898886858281807f7d7a77766c6b6362),(B 0x8f8e8b89868582807c7a776d6b 24 (K 0x7f7d) (K 0x7f7d)),(P 0x84807b777573)]

theorem checkHp1_p57_15_35 : checkKAll (57) (107) 15 35 (Nat.land 0x180400886102c205 (rangeMask 15 35)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_35 = true := by rfl

def hp1Cert_p57_15_39 : List CertTree :=
[(B 0x868075 24 D (B 0x9081 30 D (B 0x8b8a7f 29 (B 0x7e7a 35 (K 0x8474) (K 0x8474)) (B 0x7e7a 35 (K 0x8474) (K 0x8474))))),(B 0x928b86858481807e 24 D (K 0x7f)),(B 0x8c8b868584818077 24 D (B 0x93 30 D (B 0 29 (K 0x7e7a) (K 0x7e7a))))]

theorem checkHp1_p57_15_39 : checkKAll (57) (111) 15 39 (Nat.land 0x180400886102c205 (rangeMask 15 39)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_39 = true := by rfl

def hp1Cert_p57_15_50 : List CertTree :=
[(B 0x8680716c6b6a 30 D (B 0x8a 35 D (B 0x907674 24 (B 0x7f6e 39 D (B 0x7d 29 (K 0x7a73) (K 0x7a73))) (B 0x7f6e 29 (B 0x7a73 39 (K 0x7d70) (K 0x7d70)) (B 0x7a73 39 (K 0x7d70) (K 0x7d70)))))),(B 0xac84c5b9b0a190868077716e6b65625c58 39 D (B 0x918b 35 D (B 0x7d 30 D (B 0x94 29 (K 0x7a73) (K 0x7a73))))),(B 0x9586807f7d787776 35 D (B 0xb18882 30 D (K 0))),(P 0x757473716c6b6a),(P 0x757473716c6b6a),(B 0x8b8685807d77767571 30 D (B 0x7f 35 D (B 0x74 29 (K 0x7a73) (K 0x7a73))))]

theorem checkHp1_p57_15_50 : checkKAll (57) (122) 15 50 (Nat.land 0x180400886102c205 (rangeMask 15 50)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_50 = true := by rfl

def hp1Cert_p57_15_59 : List CertTree :=
[(B 0xc17d7b77736e6d655e 30 (P 0x8786837a7471706b) (P 0xa895917a7662)),(B 0x9578776f6d6665 24 (P 0xa3928d84736a) (B 0x8274736a 39 (P 0x938d75) (B 0x7a 35 (P 0x85) (B 0 30 (X 0x8e8dbb7e62 (LeafCert.inExtraNotLoss 0 2 [(-8,2),(7,-3)])) (K 0x9d8f8d807e7062))))),(B 0xbbb6ada9918f8d8b8786776d6965625e 35 (P 0x847f) (B 0x807f 24 D (B 0x94 39 (P 0x67) (X 0x7a (LeafCert.neither [21] [(51,[(-8,1)])] [51] [[(21,-1),(51,2),(65,-1),(80,1),(81,-1),(95,1),(110,-1)]] 0 1 [(-8,1)]))))),(B 0xc67b776e6d5e 30 (B 0x867d7371706b 29 (B 0x8d88 35 (B 0 39 (P 0x85) (X 0 LeafCert.inExtraK0)) (P 0x8e)) (P 0x807f)) (B 0xab95917d7a7662 29 (P 0x7f) (P 0x9488)))]

theorem checkHp1_p57_15_59 : checkKAll (57) (131) 15 59 (Nat.land 0x180400886102c205 (rangeMask 15 59)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_59 = true := by rfl

def hp1Cert_p57_15_60 : List CertTree :=
[(P 0x80),(B 0x80 35 (B 0x93 29 (P 0x7e) (B 0 30 (P 0x7f) (B 0 39 (P 0x85) (K 0)))) (P 0x84)),(B 0x8a877774 29 (B 0x8d7e 17 (P 0x72) (B 0 24 D (B 0 30 (P 0x7f) (B 0 35 (B 0x84 39 (P 0x85) (B 0 50 (X 0 LeafCert.inExtraK0) (P 0x7a))) (B 0x84 39 (P 0x85) (B 0 50 (P 0x7a) (X 0 LeafCert.inExtraK0))))))) (P 0x8d7e))]

theorem checkHp1_p57_15_60 : checkKAll (57) (132) 15 60 (Nat.land 0x180400886102c205 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (132) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (57))))) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) hp1Cert_p57_15_60 = true := by rfl

def hp0Cert_p57_15 : List (List CertTree) := [hp1Cert_p57_15_17,hp1Cert_p57_15_24,hp1Cert_p57_15_29,hp1Cert_p57_15_30,hp1Cert_p57_15_35,hp1Cert_p57_15_39,hp1Cert_p57_15_50,hp1Cert_p57_15_59,hp1Cert_p57_15_60]

theorem checkHp0_p57_15 : checkHp0Cert (57) 0x180400886102c205 15 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [17,24,29,30,35,39,50,59,60] hp0Cert_p57_15 = true := by
  unfold hp0Cert_p57_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p57_15_60 ?_
  rfl

def hp0Cert_p57_17 : List (List CertTree) :=
[[],[(K 0x9c92908e8b8a8883827d7c6e)],[(P 0x91908f8e8d8a8987),(P 0x95949291908b8a877e)],[(K 0x8f8d8c8a89888582816f6d6c),(B 0x91908c8a85 24 (K 0x8e8988817d) D),(B 0x9c98979591908c8a85 24 (P 0x817d) D)],[(P 0x908f7a),(B 0x8c85847472 24 (P 0x8988) D)],[(B 0x90846e6d6563 39 (P 0x7e7d7c7b60) (B 0x817a6f6c 30 (P 0x83807d7c7b74) (B 0x807b 35 (P 0x8c897d7c) (B 0x897d76 29 (K 0x88827f7c) (X 0x827c73 (LeafCert.neither [32,44] [] [32,44] [[(32,1),(39,1),(59,1),(65,1),(66,1),(92,1)],[(44,1),(47,1),(51,1),(54,1),(77,1),(80,1)]] 0x100120060848908100000000 1 []))))))],[(P 0x8d89807c7b776f635f5b5a)],[(P 0x90897f7c7b7a),(B 0x9d92907f7c7b787372 30 D (P 0x94)),(P 0x7472716d69),(P 0xb89f9491908f8d8a7f7e7d7c7b78726d),(P 0x84817f7e7c7b7876737270),(B 0x907c7b726e6d69 30 (P 0x7167) (B 0xa38a807d67 29 D (B 0x7f78 39 (P 0x6f) (B 0 35 (X 0x7e7673 LeafCert.inExtraK0) (X 0x76736c LeafCert.inExtraK0))))),(P 0x957c7b7772706f5c)]]

theorem checkHp0_p57_17 : checkHp0Cert (57) 0x180400886102c205 17 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [24,29,30,35,39,50,59,60] hp0Cert_p57_17 = true := by rfl

def hp0Cert_p57_24 : List (List CertTree) :=
[[],[(P 0x9392918f8e8d8a898887)],[(K 0x948f8e8d8c898887858371),(P 0xa29c979593918d8c87858371)],[(P 0x8f)],[(B 0x85b1b090807f7c786f6e6a6665 30 (P 0x958f878374) (B 0x9e8f898783 35 D (B 0x82 39 D (K 0x7d)))),(B 0xaba9958a867b74736e6b6a 39 (P 0x918f8b83) (B 0x9183 35 (P 0x85) (K 0xb1a3948f7d))),(P 0x8981807e7d7a7674736e6c6b6a),(P 0x89726e6c6b6a)],[(B 0xb0907c78776f665f 39 (P 0x756e6b) (P 0x847f7a71706b)),(P 0x918f8baba987867a777471),(P 0x89858281807f7d77767573716d6a65615f),(P 0x8985848382807f7d7a77757473716e6d),(B 0x9591908684807b7773716e6d6561 35 (P 0x89857f) (P 0x8b857f7674))],[(P 0x8f8a898584807f7a),(P 0x898583807f),(P 0x8583),(P 0x8a898583807f),(P 0x958a8476)]]

theorem checkHp0_p57_24 : checkHp0Cert (57) 0x180400886102c205 24 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [29,30,35,39,50,59,60] hp0Cert_p57_24 = true := by rfl

def hp0Cert_p57_29 : List (List CertTree) :=
[[(B 0x8f8d878682807e7876747371 35 (P 0x75) (B 0 50 D (B 0x89 39 D (K 0)))),(B 0x8a878478676664 30 (B 0x8b8577 39 (P 0x92) (B 0 50 (X 0 LeafCert.inExtraK0) (P 0x88))) (P 0x9491a6a0957f)),(P 0x8a898584),(P 0x8a898584),(B 0x8f8d878682807e7877747371 35 (P 0x75) (B 0 50 D (B 0x85 39 D (K 0))))]]

theorem checkHp0_p57_29 : checkHp0Cert (57) 0x180400886102c205 29 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [30,35,39,50,59,60] hp0Cert_p57_29 = true := by rfl

def hp0Cert_p57_30 : List (List CertTree) :=
[[(B 0x8685 39 (P 0x88) (B 0 50 (X 0 LeafCert.inExtraK0) (P 0x89))),(K 0x8986858483807f7e),(B 0x8f8d8a8786807e777473 35 (P 0x75) (B 0 39 D (B 0 50 (K 0x847a) (K 0x847a))))]]

theorem checkHp0_p57_30 : checkHp0Cert (57) 0x180400886102c205 30 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [35,39,50,59,60] hp0Cert_p57_30 = true := by rfl

def hp0Cert_p57_35 : List (List CertTree) :=
[[(P 0x8a89817f7e7873),(P 0x8a897b78),(P 0x958f8a87868480)]]

theorem checkHp0_p57_35 : checkHp0Cert (57) 0x180400886102c205 35 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [39,50,59,60] hp0Cert_p57_35 = true := by rfl

def hp0Cert_p57_39 : List (List CertTree) :=
[[(P 0x7b)]]

theorem checkHp0_p57_39 : checkHp0Cert (57) 0x180400886102c205 39 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [50,59,60] hp0Cert_p57_39 = true := by rfl

def hp0Cert_p57_50 : List (List CertTree) :=
[[(K 0x9795938f8a888786)]]

theorem checkHp0_p57_50 : checkHp0Cert (57) 0x180400886102c205 50 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [59,60] hp0Cert_p57_50 = true := by rfl

def hp0Cert_p57_59 : List (List CertTree) :=
[[]]

theorem checkHp0_p57_59 : checkHp0Cert (57) 0x180400886102c205 59 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [60] hp0Cert_p57_59 = true := by rfl

def hp0Cert_p57_60 : List (List CertTree) :=
[]

theorem checkHp0_p57_60 : checkHp0Cert (57) 0x180400886102c205 60 (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) [] hp0Cert_p57_60 = true := by rfl

def treeCert_p57 : List (List (List CertTree)) := [hp0Cert_p57_0,hp0Cert_p57_2,hp0Cert_p57_9,hp0Cert_p57_14,hp0Cert_p57_15,hp0Cert_p57_17,hp0Cert_p57_24,hp0Cert_p57_29,hp0Cert_p57_30,hp0Cert_p57_35,hp0Cert_p57_39,hp0Cert_p57_50,hp0Cert_p57_59,hp0Cert_p57_60]

theorem checkTree_p57 : checkForSCert (57) (inExtraK0 (57)) (inExtra (57)) (inLoss (57)) treeCert_p57 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(57 : Int))) = 0x180400886102c205 := by rfl
  have hA : (Nat.land 0x180400886102c205 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x180400886102c205 = [0,2,9,14,15,17,24,29,30,35,39,50,59,60] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p57
  refine checkForSCertLoop_cons checkHp0_p57_0 ?_
  refine checkForSCertLoop_cons checkHp0_p57_2 ?_
  refine checkForSCertLoop_cons checkHp0_p57_9 ?_
  refine checkForSCertLoop_cons checkHp0_p57_14 ?_
  refine checkForSCertLoop_cons checkHp0_p57_15 ?_
  refine checkForSCertLoop_cons checkHp0_p57_17 ?_
  refine checkForSCertLoop_cons checkHp0_p57_24 ?_
  refine checkForSCertLoop_cons checkHp0_p57_29 ?_
  refine checkForSCertLoop_cons checkHp0_p57_30 ?_
  refine checkForSCertLoop_cons checkHp0_p57_35 ?_
  refine checkForSCertLoop_cons checkHp0_p57_39 ?_
  refine checkForSCertLoop_cons checkHp0_p57_50 ?_
  refine checkForSCertLoop_cons checkHp0_p57_59 ?_
  refine checkForSCertLoop_cons checkHp0_p57_60 ?_
  rfl

def treeCert_p59 : List (List (List CertTree)) :=
[[[],[(P 0x908d8b8a888785)],[(B 0x918d7e7c7b75736d6c676664 21 (P 0x7869) (P 0x87828178)),(P 0x90888782817e7c7b7875736d6c6a67666463)],[(B 0x82bab1918d857f7e7b76756d6764635e5d 21 (X 0x72 LeafCert.inExtraK0) (P 0x8772)),(K 0xab96908887847c78766f6d6c6a6763),(B 0x938e8d7e6f6a696764575554 15 (B 0x8882736d6c 21 (P 0x72) (P 0x78)) (B 0x906c 21 D (K 0x787372)))],[(P 0x9694918e8d8a8885827f7e7b76706f6d6764635e5d5b5a58575552),(P 0x8784817f7673706f6d6c6a6967666463605e5d5b5a585755),(P 0x7ebab1918e847f76756f6d6c6a6766645e5d5b585755514b49),(B 0x857f7e706f6a6764635145 15 (P 0x887c7b76736c) (P 0x8e8a88766c))]],[[],[(P 0x93908e8d827f7c7b78767573726d6c6a)],[(P 0x93908e8b88877e7c7b7876736f6d6c69676463),(P 0x908e8b8887827c7b7876736f666463)],[(P 0x938d84827c7b787673706f6d6c6a6764),(X 0x8e888482817f7e7c7b787675736f6d6c69676463605d5b5a58 LeafCert.inExtraK0),(B 0x8e8a857f7b76706f6764 51 (P 0x887e7c756c6966) (P 0xc4ba96c194918d7e63))]],[[(K 0x8a88878582817f7e7c787673726f6d6c6a),(P 0x96948e8d8a8584817e7b7673706f6d6c6a69676360)]],[[(P 0x9391908e8b)]],[[]],[]]

theorem checkTree_p59 : checkForSCert (59) (inExtraK0 (59)) (inExtra (59)) (inLoss (59)) treeCert_p59 = true := by rfl

def hp0Cert_p62_9 : List (List CertTree) :=
[[],[(K 0x93908e8d8b8a888785)],[(K 0xbbaca9a69c979691908e85827f7c7b76706c6a69),(X 0xb2a99c96908e8b8a8584827f7b76757372706c69 (LeafCert.neither [44,14] [(29,[(-1,1)])] [44,14] [[(29,1),(44,1),(50,1),(51,1),(66,1),(72,1)],[(14,1),(29,1),(35,1),(66,1),(81,1),(87,1)]] 0x104000c100020000000 1 [(-1,-4)]))],[(B 0xbab1917c72706a6967 30 (B 0x8e78 24 (K 0x9694938d87) (X 0x847e6f (LeafCert.neither [50,29] [(44,[(-4,1)])] [50,29] [[(44,1),(50,1),(51,1),(57,1),(59,-1),(66,-1),(74,1),(81,1)],[(29,1),(35,1),(44,-1),(59,1),(66,1),(72,1),(81,-1),(96,1)]] 0x100000500020c000820000000 1 []))) (B 0x8e8b877875 24 (K 0x7e6f) (K 0x7e6f))),(B 0x7c737270 30 (K 0x948d8b847f787675) (X 0x938d84787675 (LeafCert.inExtraNotLoss 0x1000004040008100020000000 1 [(-10,-1),(12,-1)]))),(K 0x938b84827f7e7c7876)],[(P 0xafaca6a09794918e85827f7c787673706a69676463615e5d5b575552),(B 0xc1ba9f978d82817f7e78726c69676463615e5d 30 (P 0x6660) (X 0x90857b60 LeafCert.inExtraK0)),(P 0x817f7e7b7876757372706f6c666361),(B 0x917f767372706a676463615e5d5857555452 15 (P 0xb2a3969493908e888582) (P 0x8a7e7b78756651))]]

theorem checkHp0_p62_9 : checkHp0Cert (62) 0x240000041008200 9 (inExtraK0 (62)) (inExtra (62)) (inLoss (62)) [15,24,30,54,57] hp0Cert_p62_9 = true := by rfl

def hp0Cert_p62_15 : List (List CertTree) :=
[[],[(K 0x93908e8d8b8a8785817f7c72706f)],[(B 0xab8ebab18a887c7b7873726a63 30 (X 0x948d87 (LeafCert.inExtraNotLoss 0x1000005040204100800000000 1 [(-4,-2)])) (K 0x938b878475)),(K 0xb2acaba596938e8d8a877f7c72706f6c6a69676663)],[(B 0xb297c19693908b8882817f7c767372706a6766635e5d5b 30 (P 0x6c) (K 0)),(P 0x8a8887858482817f7e7c7b78757372706f676663),(B 0x918b7c726a6763 24 (P 0x8482817f7675737066) (P 0xa6979694908e88817f737066))]]

theorem checkHp0_p62_15 : checkHp0Cert (62) 0x240000041008200 15 (inExtraK0 (62)) (inExtra (62)) (inLoss (62)) [24,30,54,57] hp0Cert_p62_15 = true := by rfl

def hp0Cert_p62_24 : List (List CertTree) :=
[[],[(K 0x8e8b88878584827f7e7c7876)],[(P 0x8a88878582817f7e7b7876757372706f6c6766646361),(P 0x939087b5b2ac97918582817f7673727067666463615e)]]

theorem checkHp0_p62_24 : checkHp0Cert (62) 0x240000041008200 24 (inExtraK0 (62)) (inExtra (62)) (inLoss (62)) [30,54,57] hp0Cert_p62_24 = true := by rfl

def hp0Cert_p62_30 : List (List CertTree) :=
[]

theorem checkHp0_p62_30 : checkHp0Cert (62) 0x240000041008200 30 (inExtraK0 (62)) (inExtra (62)) (inLoss (62)) [54,57] hp0Cert_p62_30 = true := by rfl

def hp0Cert_p62_54 : List (List CertTree) :=
[]

theorem checkHp0_p62_54 : checkHp0Cert (62) 0x240000041008200 54 (inExtraK0 (62)) (inExtra (62)) (inLoss (62)) [57] hp0Cert_p62_54 = true := by rfl

def hp0Cert_p62_57 : List (List CertTree) :=
[]

theorem checkHp0_p62_57 : checkHp0Cert (62) 0x240000041008200 57 (inExtraK0 (62)) (inExtra (62)) (inLoss (62)) [] hp0Cert_p62_57 = true := by rfl

def treeCert_p62 : List (List (List CertTree)) := [hp0Cert_p62_9,hp0Cert_p62_15,hp0Cert_p62_24,hp0Cert_p62_30,hp0Cert_p62_54,hp0Cert_p62_57]

theorem checkTree_p62 : checkForSCert (62) (inExtraK0 (62)) (inExtra (62)) (inLoss (62)) treeCert_p62 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(62 : Int))) = 0x240000041008200 := by rfl
  have hA : (Nat.land 0x240000041008200 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x240000041008200 = [9,15,24,30,54,57] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p62
  refine checkForSCertLoop_cons checkHp0_p62_9 ?_
  refine checkForSCertLoop_cons checkHp0_p62_15 ?_
  refine checkForSCertLoop_cons checkHp0_p62_24 ?_
  refine checkForSCertLoop_cons checkHp0_p62_30 ?_
  refine checkForSCertLoop_cons checkHp0_p62_54 ?_
  refine checkForSCertLoop_cons checkHp0_p62_57 ?_
  rfl

def hp1Cert_p63_2_9 : List CertTree :=
[]

theorem checkHp1_p63_2_9 : checkKAll (63) (74) 2 9 (Nat.land 0x40940121024a04 (rangeMask 2 9)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_9 = true := by rfl

def hp1Cert_p63_2_11 : List CertTree :=
[(P 0x868483)]

theorem checkHp1_p63_2_11 : checkKAll (63) (76) 2 11 (Nat.land 0x40940121024a04 (rangeMask 2 11)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 11)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 11)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 11)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_11 = true := by rfl

def hp1Cert_p63_2_14 : List CertTree :=
[(B 0xa39f9491 9 (P 0x8d) D)]

theorem checkHp1_p63_2_14 : checkKAll (63) (79) 2 14 (Nat.land 0x40940121024a04 (rangeMask 2 14)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_14 = true := by rfl

def hp1Cert_p63_2_17 : List CertTree :=
[(P 0x90),(B 0x8e8786858482817f7d7876 9 (P 0x908f74) D),(B 0 9 (P 0x92908f) D)]

theorem checkHp1_p63_2_17 : checkKAll (63) (82) 2 17 (Nat.land 0x40940121024a04 (rangeMask 2 17)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_17 = true := by rfl

def hp1Cert_p63_2_24 : List CertTree :=
[(B 0x938f 14 (P 0x928b) (P 0x928b)),(B 0xb28c8784 14 (P 0x907c) (B 0x8d7e 9 (P 0x8e) (K 0x918e8b8a8881))),(B 0x8e8d 9 (P 0x9592) (K 0x92)),(B 0x938f 11 (P 0x8a) (B 0 14 (X 0x8d (LeafCert.inLossNotExtra [32] [(47,[(18,-1)])] [47] [[(32,1),(35,1),(44,1),(47,2),(50,1),(54,1),(57,1)]])) (K 0x8d8b)))]

theorem checkHp1_p63_2_24 : checkKAll (63) (89) 2 24 (Nat.land 0x40940121024a04 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_24 = true := by rfl

def hp1Cert_p63_2_29 : List CertTree :=
[(P 0x7e7a7874),(B 0x8784837a7873 9 (P 0x86) (B 0 14 (P 0x9290) (B 0xa49392 17 D (B 0x90817c 11 (K 0x7f76) (K 0x7f76)))))]

theorem checkHp1_p63_2_29 : checkKAll (63) (94) 2 29 (Nat.land 0x40940121024a04 (rangeMask 2 29)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_29 = true := by rfl

def hp1Cert_p63_2_32 : List CertTree :=
[(B 0x898784807877 17 D (B 0xa393908f81 14 (P 0x7c76) (B 0x76 11 (K 0x7f73) (K 0x7f73)))),(B 0x87786e69 14 D (B 0x7770 9 (P 0x716b) (B 0x92 24 (B 0x89858480726c 17 D (B 0x908b7c 11 (K 0x7f73) (K 0x7f73))) D)))]

theorem checkHp1_p63_2_32 : checkKAll (63) (97) 2 32 (Nat.land 0x40940121024a04 (rangeMask 2 32)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_32 = true := by rfl

def hp1Cert_p63_2_42 : List CertTree :=
[(P 0x887774),(B 0x8a6f 32 (B 0x9692918f8c807e7c77736e 14 (P 0x75) (B 0x85 17 (B 0 24 (P 0x7b) (B 0 29 (P 0x76) (X 0 LeafCert.inExtraK0))) (P 0x78))) (B 0x8c 17 (B 0xb0aca096827d7873 14 (P 0x947e) (P 0x8b7e)) (B 0x9182817873 14 (B 0x857e75 29 (P 0x8b) (P 0x7f)) (B 0x857e 29 (B 0x837671 24 (P 0x84) (P 0x8d)) (B 0x8e 24 (P 0x847f7b7a) (P 0x837f7b76)))))),(P 0xa3948a85827c7b787572),(B 0xb6af98968f8b8a87857d7c78726f6d 24 (P 0x706c) (X 0x90817e6c LeafCert.inExtraK0)),(P 0x8d8a8685848382817e7b7a78767372706f6d),(P 0x8a8785837e7a),(B 0x81b5988c8a8077726e6d6a 24 (P 0x897e7b7a6c) (B 0x8b7e7b6c 14 (P 0x7566) (B 0x85 29 (P 0x7667) (B 0 17 (X 0x9173 (LeafCert.neither [66] [(11,[(-1,-1)]),(26,[(-16,1)])] [11] [[(11,2),(26,1),(51,2),(66,-1),(71,1),(81,-1),(86,2),(96,2)]] 0 1 [(-16,2),(-1,-5)])) (K 0x87787369)))))]

theorem checkHp1_p63_2_42 : checkKAll (63) (107) 2 42 (Nat.land 0x40940121024a04 (rangeMask 2 42)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_42 = true := by rfl

def hp1Cert_p63_2_44 : List CertTree :=
[(B 0x8778746b696563 24 (B 0x8684817f776f 17 (B 0x90 11 (P 0x76) (B 0 14 D (B 0 29 (B 0 32 D (K 0)) (P 0x7c)))) (P 0x8f)) (P 0x908684817e)),(B 0x8786786b69 24 (B 0x9189847472706f 14 (P 0x927e) (B 0x7e 17 D (B 0x81 29 D (B 0x6d 32 (X 0x7c6a (LeafCert.inLossNotExtra [17] [(59,[(6,-1)])] [59] [[(17,1),(26,1),(39,1),(47,1),(50,1),(59,2),(72,1),(80,1),(92,1)]])) (X 0x7c6a (LeafCert.inLossNotExtra [17] [(59,[(6,-1)])] [59] [[(17,1),(26,1),(39,1),(50,1),(59,2),(72,1),(92,1)]])))))) D),(B 0x9480787673706b 24 (B 0x86847472 29 (P 0x81) (P 0x929083)) D),(B 0x858078747372706d6b 24 (B 0x9593848381 14 D (K 0)) D),(B 0x878684787473 17 (B 0x93 14 D (P 0x90)) (B 0x93817f 14 (P 0x907e7c) (X 0x7e7c (LeafCert.neither [17,32] [] [17,32] [[(17,1),(39,1),(50,1),(59,1),(72,1),(92,1)],[(32,1),(35,1),(54,1),(57,1),(74,1),(77,1)]] 0x100025000a44008900020000 1 [])))),(B 0x878578747372706d6b 14 (P 0x888381) (P 0xb2aba9928e8b)),(B 0x9487787673706b 24 (B 0x86847472 29 (P 0x81) (B 0x93928883 17 D (K 0))) D),(B 0x988380787473 9 (P 0x8f) (P 0x86))]

theorem checkHp1_p63_2_44 : checkKAll (63) (109) 2 44 (Nat.land 0x40940121024a04 (rangeMask 2 44)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_44 = true := by rfl

def hp1Cert_p63_2_47 : List CertTree :=
[(B 0x847f7d7a7874 17 D (P 0x908f)),(B 0x8a7d786968635f5a 24 (B 0x9589847a727165 17 (P 0x80) (B 0xa09381 14 (B 0x67 29 D (B 0x978d 32 D (X 0 LeafCert.inExtraK0))) (P 0x7c67))) D),(B 0x7d7869686764635f 24 (B 0x89847a72717065 29 (P 0x807f7c) (B 0x8d837f7c6d 17 D (B 0x9781 32 D (X 0 LeafCert.inExtraK0)))) D),(B 0xc49491908b85807d787372717069686764635f 24 (P 0x65) D),(B 0x8984837f7d7a787672 17 D (K 0x92807c)),(B 0x7d7870 24 (B 0x958d89847f7a7271 17 (P 0x80) (K 0x8e807c)) D),(B 0xbb948f82817d787372717069686764635f 24 (P 0x8365) D),(B 0x988c807d716f6a 24 (P 0x84b78983) (B 0x95b69283 9 (P 0x6b) (B 0x8a 17 (B 0x97 32 (B 0x73 14 (P 0x70) (B 0 29 (P 0x76) (B 0 11 (X 0x6d LeafCert.inExtraK0) (X 0x6d LeafCert.inExtraK0)))) (P 0x8773)) (P 0x78)))),(B 0x7d68635f 42 (P 0x988580787372716f6c6960) (B 0x7869 9 (B 0x86847f7a7471706b62 17 D (P 0x908f)) (B 0 24 (B 0xc18986847a7271 17 (P 0x80) (B 0x9381 29 (P 0x977f) (B 0x97 32 D (B 0 14 (B 0x766a 11 (X 0x8564 LeafCert.inExtraK0) (X 0x7f64 LeafCert.inExtraK0)) (B 0x7f7c6a 11 D (X 0 (LeafCert.inLossNotExtra [32] [(77,[(-12,-1)])] [77] [[(32,1),(35,1),(54,1),(57,1),(74,1),(77,2),(80,1)]]))))))) D)))]

theorem checkHp1_p63_2_47 : checkKAll (63) (112) 2 47 (Nat.land 0x40940121024a04 (rangeMask 2 47)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_47 = true := by rfl

def hp1Cert_p63_2_54 : List CertTree :=
[(B 0x615e 11 (B 0x985a 44 (P 0x6c6b5b) (B 0x745b 29 (B 0x837a716c 14 D (B 0x847566 17 D (P 0x8f878672))) (P 0xc5bcb2958a86837a71))) (P 0x938e7fc0bc8c877a7877706b66635a)),(B 0x985e 9 (P 0x7a787568646261) (B 0x6461 14 (P 0x7f7e7c7b7875) (B 0x66 42 (P 0x817e7c7b787675) (B 0x8a735d 24 (P 0x817e7b7876757063) D)))),(P 0x8e877f78757370),(B 0x948f8e877f787573706d6966646361 29 (P 0x957c) (B 0x7c 14 (P 0x7e) (P 0x8b))),(P 0x95857f6c),(P 0x827f7e7c7b78757370),(B 0x6d6663615e 9 (P 0x8d867f7d787574737062) (B 0x86747064 42 (B 0x957f78767573 14 D (P 0x6f)) (P 0xa495b28f8a87787569))),(P 0x937d787571705f5e)]

theorem checkHp1_p63_2_54 : checkKAll (63) (119) 2 54 (Nat.land 0x40940121024a04 (rangeMask 2 54)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_2_54 = true := by rfl

def hp0Cert_p63_2 : List (List CertTree) := [hp1Cert_p63_2_9,hp1Cert_p63_2_11,hp1Cert_p63_2_14,hp1Cert_p63_2_17,hp1Cert_p63_2_24,hp1Cert_p63_2_29,hp1Cert_p63_2_32,hp1Cert_p63_2_42,hp1Cert_p63_2_44,hp1Cert_p63_2_47,hp1Cert_p63_2_54]

theorem checkHp0_p63_2 : checkHp0Cert (63) 0x40940121024a04 2 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [9,11,14,17,24,29,32,42,44,47,54] hp0Cert_p63_2 = true := by
  unfold hp0Cert_p63_2
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_11 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_2_54 ?_
  rfl

def hp0Cert_p63_9 : List (List CertTree) :=
[[],[],[(P 0x8c8a),(P 0x9594908f8d6f)],[(P 0x8c8a),(P 0x9593928e8988),(P 0x929087)],[(P 0x8c8a8380),(P 0x8a898483807c7a77),(P 0x89888483807b7a77)],[(P 0x958bab8c898580),(P 0x8f8c8b87868580),(P 0x8f8e8c8b868580),(P 0x918f8c88858380)],[],[(B 0xa1928a838076747271 32 D (P 0x8c)),(B 0xc175746b 11 (P 0x727169) (B 0x948f888580bb928d8a836f6d 17 (P 0x73) (B 0x97 24 (B 0x84 29 (P 0x7a) (B 0 32 (P 0x77) (X 0 LeafCert.inExtraK0))) (P 0x8984)))),(B 0xa3969387867f7d7a78777473706b 24 (B 0x8f 11 (P 0x7e) (B 0 29 (B 0 32 (K 0) (P 0x80)) (P 0x83))) (P 0x8f)),(P 0xb2b1a9a3a297938b8986847a77746c6b6a),(B 0x83bba9a297938e8b8684807a77746c6b6a 11 (P 0x7c) (K 0)),(B 0x87 11 (P 0x82) (P 0xa3968c86827c)),(P 0x6f)],[(B 0x8b867f7d7c7a77 17 D (B 0x90 24 (B 0x8d 29 (B 0 32 (X 0 LeafCert.inExtraK0) (P 0x80)) (P 0x83)) (P 0x928d))),(P 0x8b867e7d7a777471706d6b686362615f),(P 0x9594867e7d6c6b),(P 0xc2bbb18f8b86817f7d7c7a777471706d6b6863615f),(P 0x867b7a77),(B 0xb2968c867d7a777471705e52 17 (P 0x93) (B 0x8e 32 (B 0x948f 14 D (P 0x8b)) (P 0x94)))],[(B 0xbe986c65 47 (P 0x68) (P 0x8c8076746a)),(B 0x66656361 47 (P 0x9086847f7d7c7a77757170685f) (B 0 17 (P 0x94938e847f7a77757270c8c7c2be7d60) (B 0x6a60 32 (P 0xadac968c877a7877716f6e) (B 0x98776f 29 (P 0xa7928d8b85837a716c) (P 0x95938e8a7f7e7cc1bfad897a75))))),(P 0xa2968e847f7d7a777572706b6966656361),(P 0x948f898685807e7c76747271),(P 0x8a84837f7e7c7a76),(P 0x8178),(P 0x827f7c7a77),(B 0x85c08d7c7b74726b6a666563 32 (P 0x7877) (P 0x988a807e77)),(P 0x93847f7d7a7775)]]

theorem checkHp0_p63_9 : checkHp0Cert (63) 0x40940121024a04 9 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [11,14,17,24,29,32,42,44,47,54] hp0Cert_p63_9 = true := by rfl

def hp1Cert_p63_11_24 : List CertTree :=
[(B 0xa9a3a29592918d8a847f7a7675727067 17 (P 0x9693) (P 0x9493)),(K 0x969391908e8d8a888784827d)]

theorem checkHp1_p63_11_24 : checkKAll (63) (98) 11 24 (Nat.land 0x40940121024a04 (rangeMask 11 24)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_11_24 = true := by rfl

def hp1Cert_p63_11_29 : List CertTree :=
[(B 0x92918f8a8583 17 (P 0x8e82) (P 0xa6979488)),(B 0x9795939291908b8a898483807f7b7a76 17 (K 0x827c) (K 0x827c))]

theorem checkHp1_p63_11_29 : checkKAll (63) (103) 11 29 (Nat.land 0x40940121024a04 (rangeMask 11 29)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_11_29 = true := by rfl

def hp1Cert_p63_11_32 : List CertTree :=
[(B 0xa692918c8a847f7c77 17 D (P 0x97948f8582)),(B 0x8c8a878281807773726e 24 (P 0x847e6f) D),(B 0x9491908f8c8a848281807c 14 (P 0x7e) (K 0x857e)),(B 0x9692918c8a857f77 24 (B 0x958b89807b 17 D (K 0x82)) D)]

theorem checkHp1_p63_11_32 : checkKAll (63) (106) 11 32 (Nat.land 0x40940121024a04 (rangeMask 11 32)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_11_32 = true := by rfl

def hp1Cert_p63_11_42 : List CertTree :=
[(B 0x8a7b7573706f6c69 32 (P 0xac92918f8c8482) (B 0xbb80 17 (B 0x85af96918772 24 (P 0x81) (B 0xa1949381 29 D (P 0x7c))) (P 0xa39493918584827f72))),(B 0xaf968a877b7873 32 (P 0xb097959492918f8c80) (B 0x9185817c76 24 (P 0x897e) (B 0x949390 29 (P 0x83) (P 0x8e)))),(P 0x8a),(P 0x8a),(P 0x959492918f8c8a878582807c7b77)]

theorem checkHp1_p63_11_42 : checkKAll (63) (116) 11 42 (Nat.land 0x40940121024a04 (rangeMask 11 42)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_11_42 = true := by rfl

def hp1Cert_p63_11_44 : List CertTree :=
[(B 0x866c6b625a58 24 (B 0x89847f7b7a7472705c 29 D (P 0x9283)) D),(B 0x968786857d72706c6b695a 24 (B 0xa293897f7b7a745c 29 D (B 0x76 32 D (X 0x7c (LeafCert.inLossNotExtra [26] [(59,[(21,-1)])] [59] [[(26,1),(32,1),(39,1),(59,2),(65,1),(72,1),(92,1)]])))) D),(B 0x89868281807f7c7b7a 29 D (X 0x8376 (LeafCert.inLossNotExtra [26] [(59,[(28,-1)])] [59] [[(26,1),(39,1),(59,2),(72,1),(92,1)]]))),(B 0xb5918f8c8682817f6462 24 (B 0x7b74 29 D (X 0x76 (LeafCert.inLossNotExtra [26] [(59,[(27,1)])] [59] [[(26,1),(39,1),(47,1),(59,2),(72,1),(80,1),(92,1)]]))) D)]

theorem checkHp1_p63_11_44 : checkKAll (63) (118) 11 44 (Nat.land 0x40940121024a04 (rangeMask 11 44)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_11_44 = true := by rfl

def hp1Cert_p63_11_47 : List CertTree :=
[(B 0x7d685f5a58 42 (P 0x8683807b757371706c6951) (B 0xc1aa968c8a6c 24 (B 0xa6959189847b747159 32 D (B 0x8073 29 D (B 0x76 17 (X 0x6a LeafCert.inExtraK0) (X 0x6a LeafCert.inExtraK0)))) D)),(B 0x8a877d726c 24 (B 0xa2939189847b7a71 14 (B 0x856d 29 D (B 0 32 D (X 0 LeafCert.inExtraK0))) (P 0x928e6d)) D),(B 0x918a8982817d7b7a72 32 D (B 0x8073 14 (B 0x8574 29 D (X 0 LeafCert.inExtraK0)) (P 0x928574))),(B 0x8c8a7d7b71 14 (P 0x756f) (B 0xbb86 17 (P 0xa09682818073) (B 0x818073 32 (P 0x8b878582) (B 0x9285827c 24 (P 0x7a) (B 0 29 (P 0x84) (K 0)))))),(B 0x7d685f5a58 42 (P 0x6f6c6951) (B 0xc1aa968c866c 24 (B 0x897f7b7a747159 29 D (P 0x928b858376)) D))]

theorem checkHp1_p63_11_47 : checkKAll (63) (121) 11 47 (Nat.land 0x40940121024a04 (rangeMask 11 47)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_11_47 = true := by rfl

def hp1Cert_p63_11_54 : List CertTree :=
[(B 0xbe986c67 47 (P 0x716a) (B 0x766a 42 (B 0x7b6f 17 (P 0x7869) (B 0x82 32 (P 0x85817e) (B 0xa7969185 24 (B 0x90 29 (P 0x8d8b) (P 0x8d8b)) (P 0x9081)))) (P 0x94af918d8a857e7b726f))),(P 0x8a84817e),(B 0xbb7e7b7773726f6c6766 32 (P 0x8b878281) (B 0xa7969185 24 (P 0x8370) (P 0x8b8481))),(P 0x9e988685807b767372),(P 0x716c)]

theorem checkHp1_p63_11_54 : checkKAll (63) (128) 11 54 (Nat.land 0x40940121024a04 (rangeMask 11 54)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 54)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 54)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_11_54 = true := by rfl

def hp0Cert_p63_11 : List (List CertTree) := [hp1Cert_p63_11_24,hp1Cert_p63_11_29,hp1Cert_p63_11_32,hp1Cert_p63_11_42,hp1Cert_p63_11_44,hp1Cert_p63_11_47,hp1Cert_p63_11_54]

theorem checkHp0_p63_11 : checkHp0Cert (63) 0x40940121024a04 11 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [14,17,24,29,32,42,44,47,54] hp0Cert_p63_11 = true := by
  unfold hp0Cert_p63_11
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_11_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_11_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_11_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_11_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_11_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_11_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_11_54 ?_
  rfl

def hp1Cert_p63_14_24 : List CertTree :=
[(X 0x9d97968e8d8b8887858482 (LeafCert.inLossNotExtra [44] [(47,[(23,1)])] [47] [[(44,1),(47,2),(50,1),(54,1),(57,1)]]))]

theorem checkHp1_p63_14_24 : checkKAll (63) (101) 14 24 (Nat.land 0x40940121024a04 (rangeMask 14 24)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_14_24 = true := by rfl

def hp1Cert_p63_14_29 : List CertTree :=
[(B 0x95a6a394928f8887858382 24 (P 0x81) D),(P 0x92898885)]

theorem checkHp1_p63_14_29 : checkKAll (63) (106) 14 29 (Nat.land 0x40940121024a04 (rangeMask 14 29)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_14_29 = true := by rfl

def hp1Cert_p63_14_32 : List CertTree :=
[(P 0xac979493b5a6928e8c888782807f7e77767573706f6e6a6964),(B 0x8c89868480 17 (X 0x938f LeafCert.inExtraK0) (K 0x93908f8d8b8885)),(B 0xa6a392918c88858061 24 (X 0x8d LeafCert.inExtraK0) D)]

theorem checkHp1_p63_14_32 : checkKAll (63) (109) 14 32 (Nat.land 0x40940121024a04 (rangeMask 14 32)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_14_32 = true := by rfl

def hp1Cert_p63_14_42 : List CertTree :=
[(B 0xab988a726f6c6967645a58 29 (P 0x9f95938e8d8785827f7b767560) (B 0xb0968e877e76756a 24 (P 0x94938d856d6665) (P 0x94938d85737066))),(P 0x908f8a63),(P 0x9895948d8a858483827f),(P 0x908f8a63)]

theorem checkHp1_p63_14_42 : checkKAll (63) (119) 14 42 (Nat.land 0x40940121024a04 (rangeMask 14 42)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_14_42 = true := by rfl

def hp1Cert_p63_14_44 : List CertTree :=
[(B 0x96877d756f6b695d5855 24 (B 0xb2938685827e747371706d59 29 (P 0x83) (P 0x928b83)) D),(B 0x938986847f7e7a756c6b66 29 (P 0x8d8b) (P 0x928d8b8583)),(B 0x988a6e6c6b67625a58 24 (P 0x59) (P 0x89858483807675746966))]

theorem checkHp1_p63_14_44 : checkKAll (63) (121) 14 44 (Nat.land 0x40940121024a04 (rangeMask 14 44)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_14_44 = true := by rfl

def hp1Cert_p63_14_47 : List CertTree :=
[(B 0x7d685f5d5b55 42 (P 0xa19794928a8785838280767571706f6c54) (B 0x878275706f69 24 (B 0x937f7e74716d59 29 D (B 0x8e8d88837c 32 D (X 0 LeafCert.inExtraK0))) D)),(B 0x89847e7d75 17 (B 0x9386857f74 29 D (B 0x8f8d 32 D (X 0 LeafCert.inExtraK0))) (B 0x8b867c74 29 (P 0x8d83) (B 0x97958d83 32 D (X 0x76 LeafCert.inExtraK0)))),(P 0xa19d9896928a858483807d7b76757170),(B 0x7d685f5d5b55 42 (P 0x81807271706f6c54) (B 0xaa968c6f 24 (B 0x89867f7e7471706d59 29 D (B 0x97958e8d83 32 D (X 0 LeafCert.inExtraK0))) D))]

theorem checkHp1_p63_14_47 : checkKAll (63) (124) 14 47 (Nat.land 0x40940121024a04 (rangeMask 14 47)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_14_47 = true := by rfl

def hp1Cert_p63_14_54 : List CertTree :=
[(B 0x6663615e5d 42 (P 0x82817b7875) (P 0x94938e8a8784827f787572706d69)),(P 0x89888685807a767471706a),(B 0x988a83726f6c 24 (B 0xbb958d86807e 32 (P 0x8778) (X 0 (LeafCert.neitherK0 [(81,[(11,1),(12,1),(21,2),(22,1),(26,-1),(27,1)]),(66,[(11,-1),(21,1),(26,-1)]),(65,[(11,1)]),(50,[(21,1)]),(35,[(6,1)]),(51,[(12,-1)])]))) D),(P 0x8d8c8a8784817e73726e),(B 0x988a82817b 32 (P 0x8d847f7e7c78) (B 0xbbb3ac969291 24 (P 0x807c) (P 0x867c))),(P 0x8584bba495938f86807b74706a),(B 0xb58c837d 42 (P 0x817e7b) (P 0x9e96928a))]

theorem checkHp1_p63_14_54 : checkKAll (63) (131) 14 54 (Nat.land 0x40940121024a04 (rangeMask 14 54)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (63))))) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) hp1Cert_p63_14_54 = true := by rfl

def hp0Cert_p63_14 : List (List CertTree) := [hp1Cert_p63_14_24,hp1Cert_p63_14_29,hp1Cert_p63_14_32,hp1Cert_p63_14_42,hp1Cert_p63_14_44,hp1Cert_p63_14_47,hp1Cert_p63_14_54]

theorem checkHp0_p63_14 : checkHp0Cert (63) 0x40940121024a04 14 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [17,24,29,32,42,44,47,54] hp0Cert_p63_14 = true := by
  unfold hp0Cert_p63_14
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_14_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_14_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_14_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_14_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_14_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_14_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p63_14_54 ?_
  rfl

def hp0Cert_p63_17 : List (List CertTree) :=
[[],[(K 0x9392908f8e8d8b8887848382)],[(P 0x9290),(B 0x94928c87858281806d6967646160 24 (X 0x8f83 LeafCert.inExtraK0) D)],[(P 0x938f8a89625d),(P 0x97948e8d8a88878582817f),(B 0xb3b0afa9a19895928c8a8785807c7b787763 29 (P 0x75) (X 0 LeafCert.inExtraK0))],[(B 0x9693878682817f786f6d6b69 29 (B 0x95 32 (X 0x88 LeafCert.inExtraK0) (P 0x9288)) (B 0x9583 32 (P 0x9288) (X 0x887c (LeafCert.neither [32,47] [] [32,47] [[(32,1),(39,1),(59,1),(65,1),(72,1),(92,1)],[(47,1),(50,1),(54,1),(57,1),(74,1),(77,1)]] 0x100025020a44808100000000 1 [])))),(B 0x95ab988a85726f6d6c6b69645d5855 24 (P 0x59) (B 0x88878281807f7e787473706a675b 29 D (B 0 32 D (K 0))))],[(B 0x938782817f7d787473 32 D (P 0x8f8b8580)),(B 0xab98878582807d787673 24 (P 0x938f83) (P 0x9283)),(B 0x87827f7d787372705b 42 (P 0x988581806f) (B 0x85 24 (B 0x93868171 32 (P 0x80) (P 0x928b80)) D))],[(P 0x8f8e8d8784827f7e7c78),(B 0x8eaf948c8784817f7c78757372 24 D (P 0x90)),(P 0x8e8a8784827f7e7c78),(B 0x8e878684827f7b78757473726d 29 (B 0x8d 24 D (B 0 32 (B 0 42 (X 0 LeafCert.inExtraK0) D) (P 0x81))) (P 0x8d))]]

theorem checkHp0_p63_17 : checkHp0Cert (63) 0x40940121024a04 17 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [24,29,32,42,44,47,54] hp0Cert_p63_17 = true := by rfl

def hp0Cert_p63_24 : List (List CertTree) :=
[[],[(X 0x9694928f8e8d8c898886856c60 (LeafCert.inExtraNotLoss 0x121000000908000000000 1 []))],[],[(B 0x95938d897b7a757471706d6c6b 32 (X 0x8e LeafCert.inExtraK0) (P 0x8b)),(K 0x96959492908f8c8b898786837f6e6b),(P 0x97918f8a89)],[(B 0x958d8c89867f7d7c7a 32 (X 0x8b LeafCert.inExtraK0) (K 0x928b888580)),(B 0x8f8c8b89 29 (P 0x8d) (P 0x90)),(P 0x958f8c8a89867b7a),(B 0x968c897f7d7b7a7471706d 42 (B 0x97ac94aba3988a 29 D (P 0x76)) (B 0x86 32 (B 0x908f8e 29 (X 0x8885 LeafCert.inExtraK0) (P 0x8885)) (B 0x948e80 29 (P 0x8b85) (X 0x8b8885 (LeafCert.inLossNotExtra [54] [(77,[(10,-1)])] [77] [[(54,1),(57,1),(74,1),(77,2),(80,1)]])))))]]

theorem checkHp0_p63_24 : checkHp0Cert (63) 0x40940121024a04 24 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [29,32,42,44,47,54] hp0Cert_p63_24 = true := by rfl

def hp0Cert_p63_29 : List (List CertTree) :=
[[(P 0xa39895939291908f8d8a858482)],[(P 0x6f6e6d6b696762)],[(B 0xa6978e8d8c 42 (P 0x8a) D),(P 0x94918e8d8c8b)],[(P 0x908e8d8a),(P 0x8e8d77),(P 0x90a394938f888580),(B 0x8c837e7d 42 (P 0xa69892918a) D)]]

theorem checkHp0_p63_29 : checkHp0Cert (63) 0x40940121024a04 29 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [32,42,44,47,54] hp0Cert_p63_29 = true := by rfl

def hp0Cert_p63_32 : List (List CertTree) :=
[[],[(P 0x9591)],[(P 0x9286858382),(B 0x94926a68 42 (P 0x90) D)],[(P 0x7d7c78)]]

theorem checkHp0_p63_32 : checkHp0Cert (63) 0x40940121024a04 32 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [42,44,47,54] hp0Cert_p63_32 = true := by rfl

def hp0Cert_p63_42 : List (List CertTree) :=
[[],[(P 0x97958a86)],[(P 0x98959391),(P 0x939291)]]

theorem checkHp0_p63_42 : checkHp0Cert (63) 0x40940121024a04 42 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [44,47,54] hp0Cert_p63_42 = true := by rfl

def hp0Cert_p63_44 : List (List CertTree) :=
[]

theorem checkHp0_p63_44 : checkHp0Cert (63) 0x40940121024a04 44 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [47,54] hp0Cert_p63_44 = true := by rfl

def hp0Cert_p63_47 : List (List CertTree) :=
[]

theorem checkHp0_p63_47 : checkHp0Cert (63) 0x40940121024a04 47 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [54] hp0Cert_p63_47 = true := by rfl

def hp0Cert_p63_54 : List (List CertTree) :=
[]

theorem checkHp0_p63_54 : checkHp0Cert (63) 0x40940121024a04 54 (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) [] hp0Cert_p63_54 = true := by rfl

def treeCert_p63 : List (List (List CertTree)) := [hp0Cert_p63_2,hp0Cert_p63_9,hp0Cert_p63_11,hp0Cert_p63_14,hp0Cert_p63_17,hp0Cert_p63_24,hp0Cert_p63_29,hp0Cert_p63_32,hp0Cert_p63_42,hp0Cert_p63_44,hp0Cert_p63_47,hp0Cert_p63_54]

theorem checkTree_p63 : checkForSCert (63) (inExtraK0 (63)) (inExtra (63)) (inLoss (63)) treeCert_p63 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(63 : Int))) = 0x40940121024a04 := by rfl
  have hA : (Nat.land 0x40940121024a04 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x40940121024a04 = [2,9,11,14,17,24,29,32,42,44,47,54] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p63
  refine checkForSCertLoop_cons checkHp0_p63_2 ?_
  refine checkForSCertLoop_cons checkHp0_p63_9 ?_
  refine checkForSCertLoop_cons checkHp0_p63_11 ?_
  refine checkForSCertLoop_cons checkHp0_p63_14 ?_
  refine checkForSCertLoop_cons checkHp0_p63_17 ?_
  refine checkForSCertLoop_cons checkHp0_p63_24 ?_
  refine checkForSCertLoop_cons checkHp0_p63_29 ?_
  refine checkForSCertLoop_cons checkHp0_p63_32 ?_
  refine checkForSCertLoop_cons checkHp0_p63_42 ?_
  refine checkForSCertLoop_cons checkHp0_p63_44 ?_
  refine checkForSCertLoop_cons checkHp0_p63_47 ?_
  refine checkForSCertLoop_cons checkHp0_p63_54 ?_
  rfl

def hp1Cert_p65_0_9 : List CertTree :=
[]

theorem checkHp1_p65_0_9 : checkKAll (65) (74) 0 9 (Nat.land 0x48040040208201 (rangeMask 0 9)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (65))))) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) hp1Cert_p65_0_9 = true := by rfl

def hp1Cert_p65_0_15 : List CertTree :=
[(P 0x99969391908e8b)]

theorem checkHp1_p65_0_15 : checkKAll (65) (80) 0 15 (Nat.land 0x48040040208201 (rangeMask 0 15)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (65))))) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) hp1Cert_p65_0_15 = true := by rfl

def hp1Cert_p65_0_21 : List CertTree :=
[(P 0xac97969493908e8d8b8884827f7e7b787573),(B 0xaf9997918e8b88827f7370 9 (P 0x93908d877e7b75) (K 0x908d8a877b7572))]

theorem checkHp1_p65_0_21 : checkKAll (65) (86) 0 21 (Nat.land 0x48040040208201 (rangeMask 0 21)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (65))))) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) hp1Cert_p65_0_21 = true := by rfl

def hp1Cert_p65_0_30 : List CertTree :=
[(P 0x94938e8b8884827f7e7b7573),(B 0x97948e8a8884827f7e7b7573 15 (K 0x8178) (K 0x8178))]

theorem checkHp1_p65_0_30 : checkKAll (65) (95) 0 30 (Nat.land 0x48040040208201 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (65))))) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) hp1Cert_p65_0_30 = true := by rfl

def hp1Cert_p65_0_42 : List CertTree :=
[(B 0x85766a64635e5b 30 (P 0xb8b2aca9a6a399979694918e8b88827f73706d5d) (B 0x5d 21 (P 0x96938a7bc7c4b5aba299948e8b827f736d) (B 0x7e6f 15 (K 0x7b72cac7c6afaba99690827f7c78757360) (K 0xaf979693918e8d8a82817f78736c6960)))),(B 0xcaa69993918e8b85827f7c7b78767372706d6c6463 21 D (X 0x9081 LeafCert.inExtraK0)),(B 0x8b76706d6a64635e 15 (P 0x9997969391908885b8948e8a827f7360) (P 0xac9c9996949391908e82817f7b7875736c60))]

theorem checkHp1_p65_0_42 : checkKAll (65) (107) 0 42 (Nat.land 0x48040040208201 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (65))))) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) hp1Cert_p65_0_42 = true := by rfl

def hp1Cert_p65_0_51 : List CertTree :=
[(B 0x7fd0cfc9c6857c766c5e5b 15 (B 0x7360 21 (P 0x9993918b84) (B 0x9772cab8a999938b8481 30 D (P 0x75))) (B 0xb8aba5999793918a75736960 21 D (B 0 30 D (K 0)))),(B 0xcf7f73706a63 9 (B 0xb799856d 21 (P 0xb88b8884) (B 0xb2aba6978eb884 30 D (P 0x82))) (B 0x977c6d69 21 (B 0x84beb58d88 30 (P 0x968e81) (P 0x78)) (B 0x998d8884 30 (P 0x786f66) (P 0x8782817566)))),(P 0xab96948784827f7e7c7573706d6a69),(P 0xab9996948e87827f7e7c7573706d6a69),(B 0xc6766c635e5b 15 (P 0x8eb8aba9a29997938b85817f7c73706a6960) (B 0x857bc49997938d8a88817f7c75736a6960 21 D (B 0 30 D (K 0))))]

theorem checkHp1_p65_0_51 : checkKAll (65) (116) 0 51 (Nat.land 0x48040040208201 (rangeMask 0 51)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (65))))) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) hp1Cert_p65_0_51 = true := by rfl

def hp1Cert_p65_0_54 : List CertTree :=
[(B 0x857c736d6a64615e5b584f 15 (B 0x96948e8b887f7654 30 (B 0 42 (P 0xc7b8a399978d60) (P 0x93908d8a69605d51)) (P 0xd0a99990816c)) (B 0x996c6054 30 (P 0x817e7b787563) (P 0x84817563))),(P 0x99938a81cac196948e8d8b88857f7c7673706d6a6461605e5b58),(B 0x8bcdc1beb5999794938e85847f7c7673706d6a61605e5b 30 (P 0x5d) (P 0x69)),(P 0x8e8a8882817e7c7b7876757372706f6d6a696664605e),(B 0x857c7673706d6a64615e5b58 30 (B 0x88 15 (B 0xb8afa999979694908e8d8b7f54 21 (P 0x66) (P 0x5a)) (P 0x7f6f69d0998e8a81756054)) (P 0x877ecac49694908eb4978b8882635d)),(B 0x8575706d6a69574b 9 (P 0x8a817e7873726f6c) (B 0x73 15 (P 0x8a887f7c) (B 0x8e7c 42 (P 0x887f76726f) (P 0x94b490726f))))]

theorem checkHp1_p65_0_54 : checkKAll (65) (119) 0 54 (Nat.land 0x48040040208201 (rangeMask 0 54)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (65))))) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) hp1Cert_p65_0_54 = true := by rfl

def hp0Cert_p65_0 : List (List CertTree) := [hp1Cert_p65_0_9,hp1Cert_p65_0_15,hp1Cert_p65_0_21,hp1Cert_p65_0_30,hp1Cert_p65_0_42,hp1Cert_p65_0_51,hp1Cert_p65_0_54]

theorem checkHp0_p65_0 : checkHp0Cert (65) 0x48040040208201 0 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [9,15,21,30,42,51,54] hp0Cert_p65_0 = true := by
  unfold hp0Cert_p65_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p65_0_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p65_0_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p65_0_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p65_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p65_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p65_0_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p65_0_54 ?_
  rfl

def hp0Cert_p65_9 : List (List CertTree) :=
[[],[],[(B 0x88827c76 21 (P 0xa6969391908e8b8a8784817e7875) (K 0xa6a3a2999794938e87817e7875)),(P 0x908e8d8b88878482817e7c7b7876)],[(B 0xc1a099857c76736d6a69676463 21 (B 0xab8a84 30 (X 0x8e82786c (LeafCert.neitherK0 [(72,[(-4,1),(8,-1),(20,1)]),(66,[(2,1),(8,-1),(14,-1),(20,1)]),(50,[(8,1)]),(44,[(2,-1),(14,-1),(23,1),(29,2)]),(11,[(2,1)]),(39,[(29,-1)])])) (P 0x8d8b878266)) (B 0xb297ab8a75 30 (P 0x918e8b) (P 0x908e8782))),(P 0x93908e8d8b88878581),(P 0x8b8a88878581)],[(B 0x827f7c7675736d6a 42 (P 0x8e8a8885847b726c) (B 0x937b726c 21 (P 0x7e6f) (P 0x918e8881))),(B 0x96bbb2938a85847f7c7b76757372 21 D (B 0 30 (P 0x8b82) (K 0x82)))],[(B 0x9985766d6a696764615e5d5855 30 (B 0x918b63 21 (B 0x84 42 (P 0x8d8a817e7b726f6c66605a) (P 0x938e817e726c605a)) (B 0x8e8784787566 42 (P 0x726c605a) (P 0x817e6c605a))) (B 0x9682b7a994918e8b8463 21 (P 0x878166) (P 0x757266))),(B 0x93888482817c767573726c6a676461605d 30 (X 0xac91908a7b78 LeafCert.inExtraK0) (P 0x94908e7e7b6663)),(P 0xb5a99f96918b817c78767573706d6c6a6766),(B 0x948ac193888482817c7675736d6c6a676461605d 30 (P 0x7866) (P 0x908b8763)),(B 0x9794918b8885827f7c76736d6a6764615b585755 15 (B 0x96 42 (B 0x8d6c5d 21 (P 0x938472605a) (P 0x7e72605a)) (P 0x8a756c605d)) (P 0x6954))]]

theorem checkHp0_p65_9 : checkHp0Cert (65) 0x48040040208201 9 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [15,21,30,42,51,54] hp0Cert_p65_9 = true := by rfl

def hp0Cert_p65_15 : List (List CertTree) :=
[[],[(X 0xac9d9794918e8b8a8884827f7c7b75726f6d6c (LeafCert.neither [44,50] [(29,[(20,1)])] [44,50] [[(29,1),(35,1),(44,1),(66,1),(72,1),(81,1)],[(29,-1),(35,-1),(50,1),(51,1),(57,1),(59,1),(72,-1),(81,-1)]] 0x40a0c100000000000 1 [(20,3)]))],[(B 0xa9999385827f7c7673726d6a5d5b 30 (X 0x94918e7563 LeafCert.inExtraK0) (P 0x908e8d7e7b78756c6660)),(P 0x99949391908e8d888785827f7e7c7b78767573726f6d63)],[(B 0x827f7c736d6a 42 (P 0x908d87b87e72caa999938584) (B 0xb5aba5999485847269 30 (X 0x81 LeafCert.inExtraK0) (P 0x9081))),(K 0xcabbb2a6a596949391908b88827f7e7573726f6d6a66),(B 0xb2a6937c72cac6bb9985847f7b767366 30 (P 0x6f) (P 0x888782756a))],[(B 0x998e8584827f7c7675706d6a69 30 (P 0x91908b8a6f) (P 0x948b8a81786f)),(P 0x948b8a858482817f7e7c78767573726c6a6966),(B 0xa9938d8b8885847f7e7c767573726d6a696661 30 (P 0x786f6c63) (P 0x87826f6c63)),(B 0x7f756d6a69 42 (P 0x9794b1aea8a599847c76726f6c) (B 0 30 (P 0x93918e8b8a847c7b73) (B 0x90c19997c0a8918a7c 21 (P 0x817e786f) (P 0x948584827e66))))]]

theorem checkHp0_p65_15 : checkHp0Cert (65) 0x48040040208201 15 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [21,30,42,51,54] hp0Cert_p65_15 = true := by rfl

def hp0Cert_p65_21 : List (List CertTree) :=
[[(P 0xa3979694918e8d8b8a888582817f7e7b)],[(P 0x8d8a8785827b7875737270)],[(P 0x908e8b88858482817f7c78767573),(P 0x8e8a88878584827f7c7b78767573),(B 0x7f7c757372706f6966 42 (P 0x8a7b) D)]]

theorem checkHp0_p65_21 : checkHp0Cert (65) 0x48040040208201 21 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [30,42,51,54] hp0Cert_p65_21 = true := by rfl

def hp0Cert_p65_30 : List (List CertTree) :=
[[],[(P 0x8482)],[(B 0x8b8785827f7c7875726f69 42 (P 0x9694938e8d8a887e) D)]]

theorem checkHp0_p65_30 : checkHp0Cert (65) 0x48040040208201 30 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [42,51,54] hp0Cert_p65_30 = true := by rfl

def hp0Cert_p65_42 : List (List CertTree) :=
[[],[(P 0xa6a099979491908e8b8a888785847e7c7b7675)]]

theorem checkHp0_p65_42 : checkHp0Cert (65) 0x48040040208201 42 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [51,54] hp0Cert_p65_42 = true := by rfl

def hp0Cert_p65_51 : List (List CertTree) :=
[]

theorem checkHp0_p65_51 : checkHp0Cert (65) 0x48040040208201 51 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [54] hp0Cert_p65_51 = true := by rfl

def hp0Cert_p65_54 : List (List CertTree) :=
[]

theorem checkHp0_p65_54 : checkHp0Cert (65) 0x48040040208201 54 (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) [] hp0Cert_p65_54 = true := by rfl

def treeCert_p65 : List (List (List CertTree)) := [hp0Cert_p65_0,hp0Cert_p65_9,hp0Cert_p65_15,hp0Cert_p65_21,hp0Cert_p65_30,hp0Cert_p65_42,hp0Cert_p65_51,hp0Cert_p65_54]

theorem checkTree_p65 : checkForSCert (65) (inExtraK0 (65)) (inExtra (65)) (inLoss (65)) treeCert_p65 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(65 : Int))) = 0x48040040208201 := by rfl
  have hA : (Nat.land 0x48040040208201 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x48040040208201 = [0,9,15,21,30,42,51,54] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p65
  refine checkForSCertLoop_cons checkHp0_p65_0 ?_
  refine checkForSCertLoop_cons checkHp0_p65_9 ?_
  refine checkForSCertLoop_cons checkHp0_p65_15 ?_
  refine checkForSCertLoop_cons checkHp0_p65_21 ?_
  refine checkForSCertLoop_cons checkHp0_p65_30 ?_
  refine checkForSCertLoop_cons checkHp0_p65_42 ?_
  refine checkForSCertLoop_cons checkHp0_p65_51 ?_
  refine checkForSCertLoop_cons checkHp0_p65_54 ?_
  rfl

end Gk04
