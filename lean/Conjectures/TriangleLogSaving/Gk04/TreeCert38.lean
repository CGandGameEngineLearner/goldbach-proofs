import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p30_2_9 : List CertTree :=
[(P 0x8584817f)]

theorem checkHp1_p30_2_9 : checkKAll (30) (41) 2 9 (Nat.land 0xc12006020c940821224225 (rangeMask 2 9)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_9 = true := by rfl

def hp1Cert_p30_2_14 : List CertTree :=
[(P 0x8280),(P 0x7d7c)]

theorem checkHp1_p30_2_14 : checkKAll (30) (46) 2 14 (Nat.land 0xc12006020c940821224225 (rangeMask 2 14)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (peelOutside (46) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_14 = true := by rfl

def hp1Cert_p30_2_17 : List CertTree :=
[(P 0x7e)]

theorem checkHp1_p30_2_17 : checkKAll (30) (49) 2 17 (Nat.land 0xc12006020c940821224225 (rangeMask 2 17)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (peelOutside (49) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_17 = true := by rfl

def hp1Cert_p30_2_21 : List CertTree :=
[(B 0x7f7b 9 D D),(P 0x817f7c7b)]

theorem checkHp1_p30_2_21 : checkKAll (30) (53) 2 21 (Nat.land 0xc12006020c940821224225 (rangeMask 2 21)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 21)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 21)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_21 = true := by rfl

def hp1Cert_p30_2_24 : List CertTree :=
[(P 0x746f),(B 0x8780 5 (P 0x7f) (B 0 9 D (K 0))),(P 0x837d7c7b766f)]

theorem checkHp1_p30_2_24 : checkKAll (30) (56) 2 24 (Nat.land 0xc12006020c940821224225 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_24 = true := by rfl

def hp1Cert_p30_2_29 : List CertTree :=
[(B 0xa3848370 14 (P 0x7c) (B 0x85 17 D (P 0x7f7e76))),(P 0x847f7a74),(B 0x7b7a76 9 D (B 0 14 D (B 0 17 D (B 0 21 (P 0x75) (K 0)))))]

theorem checkHp1_p30_2_29 : checkKAll (30) (61) 2 29 (Nat.land 0xc12006020c940821224225 (rangeMask 2 29)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_29 = true := by rfl

def hp1Cert_p30_2_35 : List CertTree :=
[(B 0x74 17 D (B 0 21 (P 0x75) (B 0 14 (K 0x73) (K 0x73)))),(B 0x7b70 9 (P 0x6e) (B 0 24 (B 0x72 14 D (B 0 17 D (B 0 21 (P 0x75) (K 0)))) D))]

theorem checkHp1_p30_2_35 : checkKAll (30) (67) 2 35 (Nat.land 0xc12006020c940821224225 (rangeMask 2 35)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (peelOutside (67) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_35 = true := by rfl

def hp1Cert_p30_2_42 : List CertTree :=
[(B 0x70696664 9 (P 0x6e67) (B 0x6a67 29 (P 0x7a6d) (B 0x7f6d 14 (B 0 17 D (P 0x6f)) (P 0x6c)))),(P 0x6e6a69),(B 0 21 (P 0x75) (B 0x8e87 9 (P 0x73) (B 0 17 D (B 0 29 D (B 0 24 (K 0x72) (K 0x72)))))),(B 0x847f 9 D (B 0 21 (P 0x73) (K 0))),(B 0x7f7a 9 (P 0x74) (B 0 17 D (B 0 21 (P 0x73) (B 0 24 (K 0x72) (K 0x72))))),(B 0x746a69 17 D (B 0 21 (P 0x75) (B 0 14 (B 0x6c 29 D (B 0 24 (K 0x72) (K 0x72))) (B 0x6c 24 (B 0x72 29 (K 0x6d) (K 0x6d)) (B 0x72 29 (K 0x6d) (K 0x6d))))))]

theorem checkHp1_p30_2_42 : checkKAll (30) (74) 2 42 (Nat.land 0xc12006020c940821224225 (rangeMask 2 42)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_42 = true := by rfl

def hp1Cert_p30_2_44 : List CertTree :=
[(P 0x857c746d66636261605e),(P 0x7372706a),(P 0x6f),(B 0x7e7b68 17 D (K 0)),(P 0x7372706a),(B 0x73706b6a646362605e 24 (B 0x72 17 D (B 0 21 (P 0x71) (B 0 29 D (K 0)))) D),(B 0x6c6b62 5 (P 0x61) (B 0x706a696663 9 (P 0x65) (B 0 17 D (B 0 21 (P 0x71) (B 0 29 D (B 0 24 (B 0x72 35 (K 0x67) (K 0x67)) (B 0x72 35 (K 0x67) (K 0x67))))))))]

theorem checkHp1_p30_2_44 : checkKAll (30) (76) 2 44 (Nat.land 0xc12006020c940821224225 (rangeMask 2 44)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_44 = true := by rfl

def hp1Cert_p30_2_47 : List CertTree :=
[(B 0x9f847f706866635e 14 D (P 0x827c6964)),(P 0x84837c746d68666360),(P 0x7068676463605f5e),(P 0x70686463605f5e),(B 0x7c686663625e 21 (P 0x6b) (P 0x8571))]

theorem checkHp1_p30_2_47 : checkKAll (30) (79) 2 47 (Nat.land 0xc12006020c940821224225 (rangeMask 2 47)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_47 = true := by rfl

def hp1Cert_p30_2_50 : List CertTree :=
[(B 0x7066635c57 42 (P 0x5a) (B 0x60 14 D (B 0x64 24 (P 0x68) (B 0x7f6e 9 (P 0x59) D)))),(B 0x63605e5c 24 (B 0x807b766e6c6662 5 (P 0x67) (B 0 17 D (B 0 21 (P 0x6b) (B 0 29 D (B 0 35 D (K 0)))))) D),(P 0x7c736e6a666463),(P 0x6f6e6b6a),(B 0x80 5 (P 0x71) (B 0 17 D (K 0))),(B 0x7a6a6563 24 (B 0x7f6e62 5 (P 0x70) (B 0 17 D (K 0))) D),(P 0x706e6a666463),(B 0x7a6a6561 5 (P 0x6663) (B 0x63 17 D (B 0 21 (P 0x6b) (B 0 35 D (B 0 14 (B 0x8264 29 D (B 0 24 (K 0x6e) (K 0x6e))) (B 0x7e64 24 (B 0x6e 29 (K 0x6d) (K 0x6d)) (B 0x6e 29 (K 0x6d) (K 0x6d)))))))),(B 0x5e5c57 5 (P 0x7c7a68666463615b) (B 0x6a646355 35 (P 0x8e86807f706e6b58) (B 0x70 21 (P 0xa77e7c72716b) (B 0x7f6b 9 (P 0x5f5953) (B 0 17 (P 0x61605b58) (B 0 29 (P 0x6766616058) (B 0 24 (B 0x6e686662 42 (K 0x60) (K 0x60)) (B 0x7c766e66 42 (K 0x60) D)))))))),(B 0x66635c57 35 (P 0x706e61) (B 0x61 44 (P 0x7c70645e5b58) (B 0xb87c605b 21 (P 0x6b) (B 0xab8571 29 (P 0x67) (P 0x7f6d6a)))))]

theorem checkHp1_p30_2_50 : checkKAll (30) (82) 2 50 (Nat.land 0xc12006020c940821224225 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_50 = true := by rfl

def hp1Cert_p30_2_51 : List CertTree :=
[(B 0x7875706157 42 (P 0x6966) (B 0xad847c72665a 14 D (P 0x8b87))),(P 0x716e6d6a65645f5e5b),(B 0x6f6c6a6964 24 (B 0x7e 17 D (B 0 29 D (B 0 35 (K 0x67) (K 0x67)))) D),(P 0x7f7c786f6d696463),(B 0x83766c6a69 9 D (K 0)),(B 0x83766c6a69 9 D D),(B 0x757370 9 (P 0x6e) (B 0 24 (B 0x7d 29 (K 0x6d) (K 0x6d)) D)),(B 0x756964 9 (P 0x867d6e6c63) (B 0 17 (B 0x7c726d 14 (B 0 24 D (B 0 29 D (P 0x76))) (P 0x6c)) (B 0 14 (B 0x7c6f6c 29 D (B 0 24 (B 0x6d 35 (K 0x67) (K 0x67)) (B 0x6d 35 (K 0x67) (K 0x67)))) (B 0x6c63 35 (B 0x67 24 (B 0x76 29 (K 0x6d) (K 0x6d)) (B 0x76 29 (K 0x6d) (K 0x6d))) (B 0x67 24 (B 0x9a84 29 (K 0x6d) (K 0x6d)) (B 0 29 (K 0xa3837b) (K 0x76726d))))))),(B 0x87756a64635e5b 17 (P 0x6f6d) (B 0 29 (P 0x786d) (B 0 35 (B 0x7870 24 (B 0x6d 42 (K 0x60) (K 0x60)) (B 0x6d 42 (K 0x60) D)) (B 0x787067 24 (B 0x6d 42 (K 0x60) (K 0x60)) (B 0x6d 42 (K 0x60) D))))),(P 0x78716d69685f),(B 0x5c57 9 (P 0x655f59) (B 0x8765 35 (P 0x838281807d75706e6354) (B 0x7d 14 (B 0x6a6964615e5d 5 (P 0x5a) (B 0 17 D (B 0 29 D (B 0 47 (P 0x5b) (B 0 24 (B 0x6d 42 (K 0x60) (K 0x60)) (B 0x6d 42 (K 0x60) D)))))) (B 0 17 (P 0x8180736e64615e) (B 0 44 (B 0x9481705e 5 (P 0x5a) (B 0x6361 29 D (B 0 47 (P 0x5b) (B 0 24 (B 0x6d 42 (K 0x60) (K 0x60)) (B 0x6d 42 (K 0x60) D))))) (B 0xa6816964615e 5 (P 0x5a) (B 0 47 (P 0x5b) (B 0 24 (B 0x6e 29 (B 0x6d 42 (K 0x60) (K 0x60)) (B 0x6d 42 (K 0x60) (K 0x60))) (B 0x6e 42 (B 0x60 29 (K 0x6d) (K 0x6d)) D)))))))))]

theorem checkHp1_p30_2_51 : checkKAll (30) (83) 2 51 (Nat.land 0xc12006020c940821224225 (rangeMask 2 51)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_51 = true := by rfl

def hp1Cert_p30_2_57 : List CertTree :=
[(P 0x6f6c),(P 0x716c5f5a),(B 0x6f66635e 17 D (B 0 29 D (B 0 42 (P 0x6d) (B 0 21 (B 0x7a75 9 (P 0x76) (P 0x71)) (B 0x8e87 9 (P 0x64) (B 0 24 (B 0x7e 35 (K 0x67) (K 0x67)) D)))))),(P 0x877a),(B 0x7f7d6a 9 D (B 0 17 D (B 0 29 (K 0x6c) (K 0x6c)))),(B 0x7e 9 (P 0x73) (B 0 17 D (B 0 24 (K 0x82) D))),(B 0x7f7d6a 9 D (B 0 17 D D)),(B 0x706f6b6663 9 (P 0x65) (B 0 17 D (B 0 21 (P 0x64) (B 0 29 D (B 0 42 D (B 0 24 (B 0x74 35 (K 0x67) (K 0x67)) D)))))),(B 0x6665635a 17 D (B 0 21 (P 0x876c6b) (B 0 35 D (B 0xa17d 42 D (B 0 24 (B 0x6e 47 (P 0x5b) (B 0 14 (B 0x5e5d 29 D (K 0)) (B 0x5d 29 (B 0x6c 44 D (K 0)) (B 0x6c 44 (K 0x5e) (K 0x5e))))) D))))),(B 0x75695a 17 D (B 0 42 D (B 0 47 (P 0x5b) (B 0x76 14 (B 0x7b6a5d 9 (P 0x5e) (B 0 24 (B 0x7e 29 D (B 0 35 (B 0x67 50 D (K 0)) (B 0x67 50 (K 0x58) (K 0x58)))) D)) (B 0x645d 9 (B 0x746e655f 44 (P 0x7b) (P 0x5e)) (B 0 24 (B 0 29 (B 0x6d6c 44 D (B 0 35 (B 0x67 50 D (K 0)) (B 0x67 50 (K 0x58) (K 0x58)))) (B 0x6d6c 35 (B 0x67 50 D (B 0 44 (K 0x5e) (K 0x5e))) (B 0x67 44 (B 0x5e 50 (K 0x58) (K 0x58)) (B 0x5e 50 (K 0x58) (K 0x58))))) D))))))]

theorem checkHp1_p30_2_57 : checkKAll (30) (89) 2 57 (Nat.land 0xc12006020c940821224225 (rangeMask 2 57)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_57 = true := by rfl

def t_p30_2_65_0 : CertTree := (B 0x4d4c4948 9 (P 0x6a595756504f4a) (B 0 24 (P 0x6aab6b68c1bcba7059) (B 0 51 (P 0xad9f9e9c7d78756e5f575654) (B 0x66635754 21 (P 0x95807e7d71625f5c56) (B 0x6e5f56 42 (P 0x6d6b6960) D)))))
theorem ct_p30_2_65_0 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 5 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_65_0 = true := by rfl
def t_p30_2_65_1 : CertTree := (B 0x5d4d 21 (P 0x656362605f5c575650) (B 0x56 51 (B 0x82787573635e57514b 17 D (B 0 29 D (B 0 47 (P 0x5b) (B 0 50 D (B 0 24 (B 0x5f 42 (K 0x60) (K 0x60)) (B 0x5f 42 (K 0x60) D)))))) (B 0x6357 24 (B 0xa6827368665f5e5953 17 D (B 0 29 D (B 0 47 (P 0x5b) (B 0 50 D (B 0 42 (K 0x60) (K 0x60)))))) (B 0x665f 42 (B 0x7e737269605e5a54 17 D (B 0 29 D (B 0 47 (P 0x5b) (B 0 50 D (K 0))))) D))))
theorem ct_p30_2_65_1 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 14 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_65_1 = true := by rfl
def t_p30_2_65_2 : CertTree := (B 0x8175736a6463605b5755514f4d 29 (P 0x5856) (P 0xa38e86615e))
theorem ct_p30_2_65_2 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 17 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_65_2 = true := by rfl
def t_p30_2_65_3 : CertTree := (P 0x6f6a6463605f5c5b57)
theorem ct_p30_2_65_3 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 21 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_65_3 = true := by rfl
def t_p30_2_65_4 : CertTree := (B 0x7d686766 17 D (B 0 29 (B 0x64 42 (K 0x60) (K 0x60)) (B 0x64 42 (K 0x60) (K 0x60))))
theorem ct_p30_2_65_4 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 24 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_65_4 = true := by rfl
def t_p30_2_65_5 : CertTree := (B 0x7e69676663 17 D (B 0 29 (K 0x64) (K 0x64)))
theorem ct_p30_2_65_5 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_65_5 = true := by rfl
def t_p30_2_65_6 : CertTree := (B 0x6a635b575655 29 (P 0x91857c72716b67645e) (B 0x675e 17 (P 0x61605f58) (B 0x7c6b58 24 (B 0x5f53 42 (K 0x60) (K 0x60)) (B 0x5f 42 (K 0x6054) D))))
theorem ct_p30_2_65_6 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_65_6 = true := by rfl
def t_p30_2_65_7 : CertTree := (B 0x635b575551 44 (P 0x706a67665e58) (B 0x7cbab2a9a57052 29 (P 0xac7f6d) (P 0x7f6d64)))
theorem ct_p30_2_65_7 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 47 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_65_7 = true := by rfl
def t_p30_2_65_8 : CertTree := (B 0x6e63605b57514d 47 (P 0x7066646155) (P 0x7f7bafaa85736a64554f))
theorem ct_p30_2_65_8 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 50 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_65_8 = true := by rfl
def t_p30_2_65_9 : CertTree := (B 0x7875635756 50 (P 0x8072716e5f5b) (B 0x806e 17 (P 0x61) (B 0 44 (B 0x69675e 29 D (B 0 47 (P 0x5b) (B 0 24 (B 0x5f 42 (K 0x60) (K 0x60)) (B 0x5f 42 (K 0x60) D)))) (B 0x5e 42 (B 0x7f7a69 47 (P 0x5b) (B 0 24 (B 0x5f 29 (K 0x64) (K 0x64)) (B 0x5f 29 (K 0x64) (K 0x64)))) (B 0x6960 24 (B 0x685f 47 (P 0x5b) (B 0 29 (K 0x64) (K 0x64))) D)))))
theorem ct_p30_2_65_9 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_65_9 = true := by rfl
def t_p30_2_65_10 : CertTree := (B 0x6b5a5652 50 D (B 0x6f6e 17 D (B 0 21 (P 0x5c57) (B 0 42 D (B 0 24 (B 0x7d5f 47 (P 0x71675b) (B 0x5b 14 (B 0x5e55 29 D (B 0 51 (K 0x57) (K 0x57))) (B 0x55 29 (B 0x64 44 D (B 0 51 (K 0x57) (K 0x57))) (B 0x64 44 (B 0x5e 51 (K 0x57) (K 0x57)) (B 0x5e 51 (K 0x57) (K 0x57)))))) D)))))
theorem ct_p30_2_65_10 : checkOneKTree (30) (97) 2 65 0x2020c940821224224 0x20000000000000004 0x10c325840a4c908864224820 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_65_10 = true := by rfl
def hp1Cert_p30_2_65 : List CertTree := [t_p30_2_65_0,t_p30_2_65_1,t_p30_2_65_2,t_p30_2_65_3,t_p30_2_65_4,t_p30_2_65_5,t_p30_2_65_6,t_p30_2_65_7,t_p30_2_65_8,t_p30_2_65_9,t_p30_2_65_10]

theorem checkHp1_p30_2_65 : checkKAll (30) (97) 2 65 (Nat.land 0xc12006020c940821224225 (rangeMask 2 65)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_65 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 2 65)) = 0x2020c940821224224 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) = 0x20000000000000004 := by rfl
  have hRem : (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (30))))) = 0x10c325840a4c908864224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_2_65
  refine checkKAll_of_dirs (cs1 := [t_p30_2_65_5,t_p30_2_65_6,t_p30_2_65_7,t_p30_2_65_8,t_p30_2_65_9,t_p30_2_65_10]) (aBits := [5,9,14,17,21,24,29]) (bBits := [35,42,44,47,50,51,57]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_2_65_0 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p30_2_65_1 ?_; refine checkKDirList_cons_tree ct_p30_2_65_2 ?_; refine checkKDirList_cons_tree ct_p30_2_65_3 ?_; refine checkKDirList_cons_tree ct_p30_2_65_4 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p30_2_65_5 ?_; refine checkKDirList_cons_tree ct_p30_2_65_6 ?_; refine checkKDirList_cons_tree ct_p30_2_65_7 ?_; refine checkKDirList_cons_tree ct_p30_2_65_8 ?_; refine checkKDirList_cons_tree ct_p30_2_65_9 ?_; refine checkKDirList_cons_tree ct_p30_2_65_10 ?_; rfl

def t_p30_2_66_0 : CertTree := (B 0xc48448 57 (P 0x867b6f6c69635a55545251) (B 0x704f4b 42 (P 0x775a) (B 0x69 9 (P 0x5b585553525149) (B 0 24 (B 0x66 14 (P 0x7b745d5855545251) (B 0 51 (P 0x85bc9c87787563) (B 0xb2877854 17 (P 0x7f7b756d6860) (B 0x756051 29 (P 0x5d) (P 0x9491856d))))) D))))
theorem ct_p30_2_66_0 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 5 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_66_0 = true := by rfl
def t_p30_2_66_1 : CertTree := (P 0x5f5e56555352504f4c)
theorem ct_p30_2_66_1 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 9 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_66_1 = true := by rfl
def t_p30_2_66_2 : CertTree := (B 0x6a665d5a55 17 (P 0x786963605e) (B 0x6f 29 (P 0x6967605e) (B 0 51 (P 0x5b) (B 0 47 (B 0x85837c71 21 (P 0x81) (P 0x5b)) (B 0 21 (P 0x5b) (B 0 50 (B 0x7a645c 35 D (B 0 24 (B 0x5e 42 (K 0x60) (K 0x60)) (B 0x5e 42 (K 0x60) D))) (B 0x7858 24 (B 0x725e 35 (B 0x67 42 (K 0x60) (K 0x60)) (B 0x67 42 (K 0x60) (K 0x60))) (B 0x725e 42 (B 0x60 35 (K 0x67) (K 0x67)) D))))))))
theorem ct_p30_2_66_2 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 14 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_66_2 = true := by rfl
def t_p30_2_66_3 : CertTree := (B 0x7866605e5b54 21 (P 0x6f6455) (B 0x6f55 29 (P 0x5d) (P 0x9d947e)))
theorem ct_p30_2_66_3 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 17 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_66_3 = true := by rfl
def t_p30_2_66_4 : CertTree := (P 0x6f696664605e5b)
theorem ct_p30_2_66_4 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 21 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_66_4 = true := by rfl
private abbrev v_p30_2_66_5 := verifyTree (30) (98) 2 66 22 false (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_66_5l : CertTree := (P 0x7a71)
theorem ct_p30_2_66_5l : v_p30_2_66_5 25 0x40000000001200004 0x40008840821220004 0x20100020c908004020000 0x201000008808004020000 [(0x200000000008000020000,0),(0x8800000000000,0),(0x1000000000004000000,0)] t_p30_2_66_5l = true := by rfl
def t_p30_2_66_5r : CertTree := (B 0x80 17 (P 0x78) (B 0 29 (B 0x6c63 35 (B 0x67 42 (K 0x60) (K 0x60)) (B 0x67 42 (K 0x60) (K 0x60))) (B 0x7b63 35 (B 0x67 42 (K 0x60) (K 0x60)) (B 0x67 42 (K 0x60) (K 0x60)))))
theorem ct_p30_2_66_5r : v_p30_2_66_5 25 0x40000000001000004 0x40008840821020004 0x20100020c908004020000 0x201000008808004020000 [(0x200000000008000020000,0),(0x8800000000000,0),(0x1000000000004000000,0)] t_p30_2_66_5r = true := by rfl
def t_p30_2_66_5 : CertTree := (B 0x746e6662 21 t_p30_2_66_5l t_p30_2_66_5r)
theorem ct_p30_2_66_5 : v_p30_2_66_5 26 0x40000000001000004 0x40008840821220004 0x8221020a0c908804220800 0x8221020000000004220800 [(0x8000000000000000000800,0x20000000000000000),(0x1000000000004000000,0),(0x20000000000000200000,0),(0x200000000000000020000,0)] t_p30_2_66_5 = true :=
  verifyTree_B (Pr1 := 0x40000000001000004) (Pc1 := 0x40008840821220004) (rem1 := 0x8221020a0c908804220800) (m1 := 0x8221020000000004220800) (c1 := [(0x8000000000000000000800,0x20000000000000000),(0x1000000000004000000,0),(0x20000000000000200000,0),(0x200000000000000020000,0)]) (r2 := 0x20100020c908004020000) (m2 := 0x201000008808004020000) (c2 := [(0x200000000008000020000,0),(0x8800000000000,0),(0x1000000000004000000,0)]) rfl rfl rfl ct_p30_2_66_5l ct_p30_2_66_5r
theorem ct_p30_2_66_5_k : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 24 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_66_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000001000004) (Pc2 := 0x40008840821220004) (r2 := 0xc325820a0c908864224800) (m2 := 0) (c2 := []) (r3 := 0x8221020a0c908804220800) (m3 := 0x8221020000000004220800) (c3 := [(0x8000000000000000000800,0x20000000000000000),(0x1000000000004000000,0),(0x20000000000000200000,0),(0x200000000000000020000,0)]) rfl rfl rfl ct_p30_2_66_5
def t_p30_2_66_6 : CertTree := (B 0x817e716c66 24 D D)
theorem ct_p30_2_66_6 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_66_6 = true := by rfl
def t_p30_2_66_7 : CertTree := (B 0x8782706b 24 (B 0x7d 17 D (B 0 21 (P 0x7a) (K 0))) D)
theorem ct_p30_2_66_7 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 35 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_7 = true := by rfl
private abbrev v_p30_2_66_8 := verifyTree (30) (98) 2 66 24 true (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_66_8l : CertTree := D
theorem ct_p30_2_66_8l : v_p30_2_66_8 25 0x40000040000020004 0x40008940821220004 0x200000a4c908000020000 0x200000a08808000020000 [(0x800008000000000,0),(0x8800000000000,0),(0x200000200000000020000,0)] t_p30_2_66_8l = true := by rfl
def t_p30_2_66_8r : CertTree := (B 0 21 (P 0x73) (B 0 29 (B 0xa37e7b 24 D (B 0 35 (K 0x67) (K 0x67))) (B 0x7e7b63 24 (B 0x76 35 (K 0x67) (K 0x67)) (B 0x76 35 (K 0x67) (K 0x67)))))
theorem ct_p30_2_66_8r : v_p30_2_66_8 25 0x40000040000000004 0x40008940821200004 0x200000a4c908000020000 0x200000a08808000020000 [(0x800008000000000,0),(0x8800000000000,0),(0x200000200000000020000,0)] t_p30_2_66_8r = true := by rfl
def t_p30_2_66_8 : CertTree := (B 0x6a666460 17 t_p30_2_66_8l t_p30_2_66_8r)
theorem ct_p30_2_66_8 : v_p30_2_66_8 26 0x40000040000000004 0x40008940821220004 0x8220000a4c908800220800 0x8220000000000800220800 [(0x8000000000000000000800,0x800000000),(0x20000000000000200000,0),(0x200000000000000020000,0)] t_p30_2_66_8 = true :=
  verifyTree_B (Pr1 := 0x40000040000000004) (Pc1 := 0x40008940821220004) (rem1 := 0x8220000a4c908800220800) (m1 := 0x8220000000000800220800) (c1 := [(0x8000000000000000000800,0x800000000),(0x20000000000000200000,0),(0x200000000000000020000,0)]) (r2 := 0x200000a4c908000020000) (m2 := 0x200000a08808000020000) (c2 := [(0x800008000000000,0),(0x8800000000000,0),(0x200000200000000020000,0)]) rfl rfl rfl ct_p30_2_66_8l ct_p30_2_66_8r
theorem ct_p30_2_66_8_k : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_8 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000040000000004) (Pc2 := 0x40008940821220004) (r2 := 0xc324820a4c908864224800) (m2 := 0) (c2 := []) (r3 := 0x8220000a4c908800220800) (m3 := 0x8220000000000800220800) (c3 := [(0x8000000000000000000800,0x800000000),(0x20000000000000200000,0),(0x200000000000000020000,0)]) rfl rfl rfl ct_p30_2_66_8
def t_p30_2_66_9 : CertTree := (B 0xb2746662 29 (P 0x6c5d) (B 0x80ad7b6c 42 (B 0x60 17 D (B 0 21 (P 0x71) (B 0 35 (K 0x67) (K 0x67)))) D))
theorem ct_p30_2_66_9 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_9 = true := by rfl
def t_p30_2_66_10 : CertTree := (P 0x686664605e5b)
theorem ct_p30_2_66_10 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 47 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_10 = true := by rfl
def t_p30_2_66_11 : CertTree := (B 0x78665c54 17 (P 0x7e7d6e605e55) (B 0 35 (P 0x706e61605e) (B 0x61 21 (P 0xa5877e7d65) (B 0x65 47 (P 0x5b5a55) (B 0x7d 42 (B 0x7a605a 29 (B 0x635d 44 D (B 0 24 (K 0x5e) (K 0x5e))) (B 0x63 24 (B 0x6e68 44 (K 0x5e) (K 0x5e)) (B 0x6e 44 (K 0x5e58) (X 0x5e (LeafCert.inExtraNotLoss 0x200020200000000020000 1 []))))) (B 0x7e76605a 24 (B 0x6e 29 (B 0x63 44 D (K 0)) (B 0x63 44 (K 0x5e) (K 0x5e))) D))))))
theorem ct_p30_2_66_11 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 50 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_11 = true := by rfl
def t_p30_2_66_12 : CertTree := (B 0x877866605e5b54 50 (P 0x81807d6e6552) (P 0x7fada37c7352))
theorem ct_p30_2_66_12 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_12 = true := by rfl
def t_p30_2_66_13 : CertTree := (B 0x665a5552 14 (B 0x7b6f6a5d54 17 D (B 0 29 D (B 0 51 D (B 0x63 42 D (B 0 24 (B 0x5e 21 (P 0x857a6b) (B 0 47 (P 0x5b) (B 0 35 (B 0x67 50 D (K 0)) (B 0x67 50 (K 0x58) (K 0x58))))) D))))) (B 0x6f54 21 (P 0xac877a6b) (B 0 47 (P 0x69645e5b) (B 0 50 (B 0x615c58 35 D (B 0x7d 17 D (B 0 42 D (B 0 24 (B 0x67 51 D (B 0 29 (B 0x63 44 D (K 0)) (B 0x63 44 (K 0x5e) (K 0x5e)))) D)))) (B 0x58 29 (B 0x7e716c 51 (P 0x6d5e) (B 0x6d 17 D (B 0 42 D (B 0 24 (B 0x83 44 D (B 0 35 (K 0x67) (K 0x67))) D)))) (B 0xad6c 51 (P 0x837c78) (B 0 17 (P 0x69605e5b) (B 0 42 (P 0x696460) (B 0 24 (B 0x83 35 (B 0x6967 44 (K 0x5e) (K 0x5e)) (B 0xa969 44 (K 0x5e) (K 0x5e))) D)))))))))
theorem ct_p30_2_66_13 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_13 = true := by rfl
def t_p30_2_66_14 : CertTree := (B 0x4d48 9 (P 0x6b5856504a) (B 0x49 24 (B 0x69beb1aeab6b68ba846659 5 (P 0x4b) (B 0 17 D (B 0 21 (P 0x5c) (B 0 47 (P 0x5b) (B 0 50 D (B 0 51 D (B 0 14 (B 0x5e54 29 D (B 0 42 (B 0x60 57 D (K 0)) (B 0x60 57 (K 0x51) (K 0x51)))) (B 0x54 29 (B 0x63 44 D (B 0 42 (B 0x60 57 D (K 0)) (B 0x60 57 (K 0x51) (K 0x51)))) (B 0x63 42 (B 0x60 57 D (B 0 44 (K 0x5e) (K 0x5e))) (B 0x60 44 (B 0x5e 57 (K 0x51) (K 0x51)) (B 0x5e 57 (K 0x51) (K 0x51)))))))))))) (B 0xaa6eb184 42 (B 0x77 21 (P 0x807b7169605c56) (B 0x7e716b56 57 D (B 0x5a 5 (P 0x4b) (B 0x45 47 (P 0x5b51) (B 0xbe695b 17 D (B 0 50 D (B 0 51 D (B 0 14 (B 0x5e54 29 D (K 0)) (B 0x54 29 (B 0x63 44 D (K 0)) (B 0x63 44 (K 0x5e) (K 0x5e))))))))))) D)))
theorem ct_p30_2_66_14 : checkOneKTree (30) (98) 2 66 0x6020c940821224224 0x40000000000000004 0xc325820a4c908864224800 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_66_14 = true := by rfl
def hp1Cert_p30_2_66 : List CertTree := [t_p30_2_66_0,t_p30_2_66_1,t_p30_2_66_2,t_p30_2_66_3,t_p30_2_66_4,t_p30_2_66_5,t_p30_2_66_6,t_p30_2_66_7,t_p30_2_66_8,t_p30_2_66_9,t_p30_2_66_10,t_p30_2_66_11,t_p30_2_66_12,t_p30_2_66_13,t_p30_2_66_14]

theorem checkHp1_p30_2_66 : checkKAll (30) (98) 2 66 (Nat.land 0xc12006020c940821224225 (rangeMask 2 66)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_66 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 2 66)) = 0x6020c940821224224 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) = 0x40000000000000004 := by rfl
  have hRem : (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 66)) (30))))) = 0xc325820a4c908864224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_2_66
  refine checkKAll_of_dirs (cs1 := [t_p30_2_66_7,t_p30_2_66_8,t_p30_2_66_9,t_p30_2_66_10,t_p30_2_66_11,t_p30_2_66_12,t_p30_2_66_13,t_p30_2_66_14]) (aBits := [5,9,14,17,21,24,29]) (bBits := [35,42,44,47,50,51,57,65]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_2_66_0 ?_; refine checkKDirList_cons_tree ct_p30_2_66_1 ?_; refine checkKDirList_cons_tree ct_p30_2_66_2 ?_; refine checkKDirList_cons_tree ct_p30_2_66_3 ?_; refine checkKDirList_cons_tree ct_p30_2_66_4 ?_; refine checkKDirList_cons_tree ct_p30_2_66_5_k ?_; refine checkKDirList_cons_tree ct_p30_2_66_6 ?_; rfl
  · refine checkKDirList_cons_tree ct_p30_2_66_7 ?_; refine checkKDirList_cons_tree ct_p30_2_66_8_k ?_; refine checkKDirList_cons_tree ct_p30_2_66_9 ?_; refine checkKDirList_cons_tree ct_p30_2_66_10 ?_; refine checkKDirList_cons_tree ct_p30_2_66_11 ?_; refine checkKDirList_cons_tree ct_p30_2_66_12 ?_; refine checkKDirList_cons_tree ct_p30_2_66_13 ?_; refine checkKDirList_cons_tree ct_p30_2_66_14 ?_; rfl

def t_p30_2_77_0 : CertTree := (B 0xc484534f4b4a434240 9 (P 0x696261605f5e41) (B 0x5f 65 D (B 0x706552 14 D (B 0x74615a46 44 (P 0x67b594837f5e) (P 0x827f5e5b)))))
theorem ct_p30_2_77_0 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 5 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_0 = true := by rfl
def t_p30_2_77_1 : CertTree := (B 0x655e5957564f4a48444342 35 (B 0xbf8474706e 24 D (P 0xad735f50)) (P 0xaa84))
theorem ct_p30_2_77_1 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 9 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_1 = true := by rfl
def t_p30_2_77_2 : CertTree := (B 0x5f5b55524f4a 21 (P 0x827167626050) (B 0x62 17 D (B 0 29 (P 0x82605e) (B 0 35 (B 0x736a 50 D (B 0 42 (B 0x60 57 D (B 0 24 (B 0x53 51 (K 0x57) (K 0x57)) (B 0x53 51 (K 0x57) (K 0x57)))) (B 0x60 24 (B 0x53 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51))) D))) (B 0x735e 57 (B 0x6f51 42 D (B 0 24 (B 0x53 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) D)) (B 0x8251 24 (B 0x53 42 (B 0x60 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) (B 0x60 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57)))) (B 0x53 42 (B 0x60 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) D)))))))
theorem ct_p30_2_77_2 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 14 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_2 = true := by rfl
def t_p30_2_77_3 : CertTree := (B 0x6660575352514f4a 42 (P 0xaea9a4a395868577) (B 0x85 24 (P 0x5f50) D))
theorem ct_p30_2_77_3 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 17 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_3 = true := by rfl
def t_p30_2_77_4 : CertTree := (P 0x87716b)
theorem ct_p30_2_77_4 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 21 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_4 = true := by rfl
private abbrev v_p30_2_77_5 := verifyTree (30) (109) 2 77 22 false (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_77_5l : CertTree := (B 0x745f5e 29 D (B 0 50 D (B 0 42 (B 0x60 51 (K 0x57) (K 0x57)) (B 0x60 51 (K 0x57) (K 0x57)))))
theorem ct_p30_2_77_5l : v_p30_2_77_5 25 0x20000000000001004004 0x2002000c140821004004 0x100100060a04108020020000 0x100100000000008020020000 [(0x100000000000008000020000,0),(0x100000000000020000000,0)] t_p30_2_77_5l = true := by rfl
def t_p30_2_77_5r : CertTree := (B 0x5f 29 (B 0x83 44 D (B 0 35 (B 0x5e 50 D (B 0 42 (B 0x60 51 (K 0x57) (K 0x57)) (B 0x60 51 (K 0x57) (K 0x57)))) (B 0x5e 42 (B 0x60 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) (B 0x60 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57)))))) (B 0x83 35 (B 0x7d 50 D (B 0 42 (B 0x60 44 (B 0x5e 51 (K 0x57) (K 0x57)) (B 0x5e 51 (K 0x57) (K 0x57))) (B 0x60 44 (B 0x5e 51 (K 0x57) (K 0x57)) (B 0x5e 51 (K 0x57) (K 0x57))))) (B 0x7d 42 (B 0x60 44 (B 0x5e 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) (B 0x5e 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57)))) (B 0x60 44 (B 0x5e 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) (B 0x5e 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57)))))))
theorem ct_p30_2_77_5r : v_p30_2_77_5 25 0x20000000000001000004 0x2002000c140821000004 0x100100060a04108020020000 0x100100000000008020020000 [(0x100000000000008000020000,0),(0x100000000000020000000,0)] t_p30_2_77_5r = true := by rfl
def t_p30_2_77_5 : CertTree := (B 0xb58466 14 t_p30_2_77_5l t_p30_2_77_5r)
theorem ct_p30_2_77_5 : v_p30_2_77_5 26 0x20000000000001000004 0x2002000c140821004004 0x100104060a0c908820020000 0x100104000000008820020000 [(0x100000000000008000020000,0),(0x4000000000800000000,0),(0x100000000000020000000,0)] t_p30_2_77_5 = true :=
  verifyTree_B (Pr1 := 0x20000000000001000004) (Pc1 := 0x2002000c140821004004) (rem1 := 0x100104060a0c908820020000) (m1 := 0x100104000000008820020000) (c1 := [(0x100000000000008000020000,0),(0x4000000000800000000,0),(0x100000000000020000000,0)]) (r2 := 0x100100060a04108020020000) (m2 := 0x100100000000008020020000) (c2 := [(0x100000000000008000020000,0),(0x100000000000020000000,0)]) rfl rfl rfl ct_p30_2_77_5l ct_p30_2_77_5r
theorem ct_p30_2_77_5_k : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 24 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x20000000000001000004) (Pc2 := 0x2002000c140821004004) (r2 := 0x90c305860a0c908864224000) (m2 := 0) (c2 := []) (r3 := 0x100104060a0c908820020000) (m3 := 0x100104000000008820020000) (c3 := [(0x100000000000008000020000,0),(0x4000000000800000000,0),(0x100000000000020000000,0)]) rfl rfl rfl ct_p30_2_77_5
def t_p30_2_77_6 : CertTree := (B 0x625f 42 (B 0x7e7b7260 14 D (B 0 44 D (B 0 35 (K 0x5e) (K 0x5e)))) D)
theorem ct_p30_2_77_6 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_6 = true := by rfl
def t_p30_2_77_7 : CertTree := (B 0xaca97f73635f 42 (B 0x60 29 D (K 0)) D)
theorem ct_p30_2_77_7 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 35 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_77_7 = true := by rfl
private abbrev v_p30_2_77_8 := verifyTree (30) (109) 2 77 35 true (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_77_8 : CertTree := (B 0x7262 14 (B 0x816c 29 D (K 0)) (B 0x6c 29 (B 0x7b 35 D (K 0)) (B 0x7b 35 (K 0x81) (K 0x81))))
theorem ct_p30_2_77_8 : v_p30_2_77_8 26 0x20000000040000000004 0x20020004140820004004 0x100104020a44100820020000 0x100104020a04100820020000 [(0x100000000200000000020000,0),(0x804000000000000,0),(0x20000100000000000,0),(0x4000000000800000000,0),(0x100000000000020000000,0)] t_p30_2_77_8 = true := by rfl
theorem ct_p30_2_77_8_k : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_77_8 = true :=
  checkOneKTree_of_verify (Pr2 := 0x20000000040000000004) (Pc2 := 0x20020004140820004004) (r2 := 0x90c304860a4c908864224000) (m2 := 0) (c2 := []) (r3 := 0x100104020a44100820020000) (m3 := 0x100104020a04100820020000) (c3 := [(0x100000000200000000020000,0),(0x804000000000000,0),(0x20000100000000000,0),(0x4000000000800000000,0),(0x100000000000020000000,0)]) rfl rfl rfl ct_p30_2_77_8
def t_p30_2_77_9 : CertTree := (B 0x7f7c73635f 42 (B 0x60 29 D (K 0)) D)
theorem ct_p30_2_77_9 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_77_9 = true := by rfl
def t_p30_2_77_10 : CertTree := (B 0x625f 42 (B 0x7e7b7260 14 D (B 0 35 D (B 0 44 (K 0x5e) (K 0x5e)))) D)
theorem ct_p30_2_77_10 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 50 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_77_10 = true := by rfl
def t_p30_2_77_11 : CertTree := (B 0x756962 42 (B 0x60 14 (B 0x78635e 29 D (B 0 50 D (K 0))) (B 0x63 29 (B 0x72 44 D (B 0 35 (B 0x5e 50 D (K 0)) (B 0x5e 50 (K 0x58) (K 0x58)))) (B 0x72 35 (B 0x78 50 D (B 0 44 (K 0x5e) (K 0x5e))) (B 0x78 44 (B 0x5e 50 (K 0x58) (K 0x58)) (B 0x5e 50 (K 0x58) (K 0x58)))))) D)
theorem ct_p30_2_77_11 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_77_11 = true := by rfl
def t_p30_2_77_12 : CertTree := (B 0x6f666252 42 D (B 0x86 24 (B 0x53 14 (B 0x745e5d 29 D (B 0 50 D (B 0 51 (K 0x57) (K 0x57)))) (B 0x5d 29 (B 0x6c 44 D (B 0 35 (B 0x5e 50 D (B 0 51 (K 0x57) (K 0x57))) (B 0x5e 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))))) (B 0x6c 35 (B 0x72 50 D (B 0 44 (B 0x5e 51 (K 0x57) (K 0x57)) (B 0x5e 51 (K 0x57) (K 0x57)))) (B 0x72 44 (B 0x5e 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) (B 0x5e 50 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))))))) D))
theorem ct_p30_2_77_12 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_77_12 = true := by rfl
def t_p30_2_77_13 : CertTree := (B 0x6b5b55524f4a 21 (P 0x6e626050) (B 0x62 17 D (B 0 50 (P 0x67605e) (B 0 44 (B 0x736a 29 D (B 0 42 (B 0x60 57 D (B 0 24 (B 0x53 51 (K 0x57) (K 0x57)) (B 0x53 51 (K 0x57) (K 0x57)))) (B 0x60 24 (B 0x53 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51))) D))) (B 0x735e 57 (B 0x6351 42 D (B 0 24 (B 0x53 29 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) D)) (B 0x6751 24 (B 0x53 29 (B 0x58 42 (B 0x60 51 (K 0x57) (K 0x57)) (B 0x60 51 (K 0x57) (K 0x57))) (B 0x58 42 (B 0x60 51 (K 0x57) (K 0x57)) (B 0x60 51 (K 0x57) (K 0x57)))) (B 0x53 42 (B 0x60 29 (B 0x58 51 (K 0x57) (K 0x57)) (B 0x58 51 (K 0x57) (K 0x57))) D)))))))
theorem ct_p30_2_77_13 : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_77_13 = true := by rfl
private abbrev v_p30_2_77_14 := verifyTree (30) (109) 2 77 11 true (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_77_14l : CertTree := (P 0x50)
theorem ct_p30_2_77_14l : v_p30_2_77_14 25 0x20040000000000200004 0x2006020c140821224004 0x100301020a0c908020020000 0x100200000008800000020000 [(0x8800000000000,0),(0x100200000000000000020000,0)] t_p30_2_77_14l = true := by rfl
def t_p30_2_77_14rl : CertTree := D
theorem ct_p30_2_77_14rl : v_p30_2_77_14 24 0x20040000000000020004 0x2006020c140821024004 0x100301020a04108020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rl = true := by rfl
def t_p30_2_77_14rrl : CertTree := D
theorem ct_p30_2_77_14rrl : v_p30_2_77_14 23 0x20040008000000000004 0x2006020c140821004004 0x100301020a04108020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rrl = true := by rfl
def t_p30_2_77_14rrrl : CertTree := (B 0x63 14 D (B 0 44 D (B 0 35 (B 0x6949 50 D (B 0 42 (B 0x60 57 D (B 0 24 (K 0x53) (K 0x53))) (B 0x60 24 (B 0x53 57 (K 0x51) (K 0x51)) D))) (B 0x69 42 (B 0x60 57 D (B 0 50 (B 0x58 65 D (B 0 24 (K 0x53) (K 0x53))) (B 0x58 24 (B 0x53 65 (K 0x49) (K 0x49)) (B 0x53 65 (K 0x49) (K 0x49))))) (B 0x60 24 (B 0x53 50 (B 0x58 65 D (B 0 57 (K 0x51) (K 0x51))) (B 0x58 57 (B 0x51 65 (K 0x49) (K 0x49)) (B 0x51 65 (K 0x49) (K 0x49)))) D)))))
theorem ct_p30_2_77_14rrrl : v_p30_2_77_14 22 0x20040000000020000004 0x20060204140821004004 0x100301020a04108020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rrrl = true := by rfl
def t_p30_2_77_14rrrrl : CertTree := (B 0x8769 50 D (B 0 14 (B 0x6a49 42 (B 0x60 57 D (B 0 24 (K 0x53) (K 0x53))) (B 0x60 24 (B 0x53 57 (K 0x51) (K 0x51)) D)) (B 0x49 42 (B 0x60 57 D (B 0 24 (B 0x53 44 (K 0x5e) (K 0x5e)) (B 0x53 44 (K 0x5e) (K 0x5e)))) (B 0x60 24 (B 0x53 44 (B 0x5e 57 (K 0x51) (K 0x51)) (B 0x5e 57 (K 0x51) (K 0x51))) D))))
theorem ct_p30_2_77_14rrrrl : v_p30_2_77_14 21 0x20040000000800000004 0x20060204140801004004 0x100301020a04008020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rrrrl = true := by rfl
def t_p30_2_77_14rrrrr : CertTree := (B 0x69 14 (B 0x6a54 42 (B 0x60 57 D (B 0 50 (B 0x58 65 D (B 0 24 (K 0x53) (K 0x53))) (B 0x58 24 (B 0x53 65 (K 0x49) (K 0x49)) (B 0x53 65 (K 0x49) (K 0x49))))) (B 0x60 24 (B 0x53 50 (B 0x58 65 D (B 0 57 (K 0x51) (K 0x51))) (B 0x58 57 (B 0x51 65 (K 0x49) (K 0x49)) (B 0x51 65 (K 0x49) (K 0x49)))) D)) (B 0x54 42 (B 0x60 57 D (B 0 50 (B 0x58 65 D (B 0 24 (B 0x53 44 (K 0x5e) (K 0x5e)) (B 0x53 44 (K 0x5e) (K 0x5e)))) (B 0x58 24 (B 0x53 44 (B 0x5e 65 (K 0x49) (K 0x49)) (B 0x5e 65 (K 0x49) (K 0x49))) (B 0x53 44 (B 0x5e 65 (K 0x49) (K 0x49)) (B 0x5e 65 (K 0x49) (K 0x49)))))) (B 0x60 24 (B 0x53 50 (B 0x58 65 D (B 0 44 (B 0x5e 57 (K 0x51) (K 0x51)) (B 0x5e 57 (K 0x51) (K 0x51)))) (B 0x58 44 (B 0x5e 57 (B 0x51 65 (K 0x49) (K 0x49)) (B 0x51 65 (K 0x49) (K 0x49))) (B 0x5e 57 (B 0x51 65 (K 0x49) (K 0x49)) (B 0x51 65 (K 0x49) (K 0x49))))) D)))
theorem ct_p30_2_77_14rrrrr : v_p30_2_77_14 21 0x20040000000000000004 0x20060204140001004004 0x100301020a04008020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rrrrr = true := by rfl
def t_p30_2_77_14rrrr : CertTree := (B 0x63 35 t_p30_2_77_14rrrrl t_p30_2_77_14rrrrr)
theorem ct_p30_2_77_14rrrr : v_p30_2_77_14 22 0x20040000000000000004 0x20060204140801004004 0x100301020a04108020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rrrr = true :=
  verifyTree_B (Pr1 := 0x20040000000000000004) (Pc1 := 0x20060204140801004004) (rem1 := 0x100301020a04108020020000) (m1 := 0x100200000000000000020000) (c1 := [(0x100200000000000000020000,0)]) (r2 := 0x100301020a04008020020000) (m2 := 0x100200000000000000020000) (c2 := [(0x100200000000000000020000,0)]) rfl rfl rfl ct_p30_2_77_14rrrrl ct_p30_2_77_14rrrrr
def t_p30_2_77_14rrr : CertTree := (B 0 29 t_p30_2_77_14rrrl t_p30_2_77_14rrrr)
theorem ct_p30_2_77_14rrr : v_p30_2_77_14 23 0x20040000000000000004 0x20060204140821004004 0x100301020a04108020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rrr = true :=
  verifyTree_B (Pr1 := 0x20040000000000000004) (Pc1 := 0x20060204140821004004) (rem1 := 0x100301020a04108020020000) (m1 := 0x100200000000000000020000) (c1 := [(0x100200000000000000020000,0)]) (r2 := 0x100301020a04108020020000) (m2 := 0x100200000000000000020000) (c2 := [(0x100200000000000000020000,0)]) rfl rfl rfl ct_p30_2_77_14rrrl ct_p30_2_77_14rrrr
def t_p30_2_77_14rr : CertTree := (B 0 51 t_p30_2_77_14rrl t_p30_2_77_14rrr)
theorem ct_p30_2_77_14rr : v_p30_2_77_14 24 0x20040000000000000004 0x2006020c140821004004 0x100301020a04108020020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14rr = true :=
  verifyTree_B (Pr1 := 0x20040000000000000004) (Pc1 := 0x2006020c140821004004) (rem1 := 0x100301020a04108020020000) (m1 := 0x100200000000000000020000) (c1 := [(0x100200000000000000020000,0)]) (r2 := 0x100301020a04108020020000) (m2 := 0x100200000000000000020000) (c2 := [(0x100200000000000000020000,0)]) rfl rfl rfl ct_p30_2_77_14rrl ct_p30_2_77_14rrr
def t_p30_2_77_14r : CertTree := (B 0x5b 17 t_p30_2_77_14rl t_p30_2_77_14rr)
theorem ct_p30_2_77_14r : v_p30_2_77_14 25 0x20040000000000000004 0x2006020c140821024004 0x100301020a0c908020020000 0x100200000008800000020000 [(0x8800000000000,0),(0x100200000000000000020000,0)] t_p30_2_77_14r = true :=
  verifyTree_B (Pr1 := 0x20040000000000000004) (Pc1 := 0x2006020c140821024004) (rem1 := 0x100301020a0c908020020000) (m1 := 0x100200000008800000020000) (c1 := [(0x8800000000000,0),(0x100200000000000000020000,0)]) (r2 := 0x100301020a04108020020000) (m2 := 0x100200000000000000020000) (c2 := [(0x100200000000000000020000,0)]) rfl rfl rfl ct_p30_2_77_14rl ct_p30_2_77_14rr
def t_p30_2_77_14 : CertTree := (B 0x66625a524f4a 21 t_p30_2_77_14l t_p30_2_77_14r)
theorem ct_p30_2_77_14 : v_p30_2_77_14 26 0x20040000000000000004 0x2006020c140821224004 0x100305820a4c908860020000 0x100200000000000000020000 [(0x100200000000000000020000,0)] t_p30_2_77_14 = true :=
  verifyTree_B (Pr1 := 0x20040000000000000004) (Pc1 := 0x2006020c140821224004) (rem1 := 0x100305820a4c908860020000) (m1 := 0x100200000000000000020000) (c1 := [(0x100200000000000000020000,0)]) (r2 := 0x100301020a0c908020020000) (m2 := 0x100200000008800000020000) (c2 := [(0x8800000000000,0),(0x100200000000000000020000,0)]) rfl rfl rfl ct_p30_2_77_14l ct_p30_2_77_14r
theorem ct_p30_2_77_14_k : checkOneKTree (30) (109) 2 77 0x2006020c940821224224 0x20000000000000000004 0x90c305860a4c908864224000 66 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_77_14 = true :=
  checkOneKTree_of_verify (Pr2 := 0x20040000000000000004) (Pc2 := 0x2006020c140821224004) (r2 := 0x90c305820a4c908864224000) (m2 := 0) (c2 := []) (r3 := 0x100305820a4c908860020000) (m3 := 0x100200000000000000020000) (c3 := [(0x100200000000000000020000,0)]) rfl rfl rfl ct_p30_2_77_14
def hp1Cert_p30_2_77 : List CertTree := [t_p30_2_77_0,t_p30_2_77_1,t_p30_2_77_2,t_p30_2_77_3,t_p30_2_77_4,t_p30_2_77_5,t_p30_2_77_6,t_p30_2_77_7,t_p30_2_77_8,t_p30_2_77_9,t_p30_2_77_10,t_p30_2_77_11,t_p30_2_77_12,t_p30_2_77_13,t_p30_2_77_14]

theorem checkHp1_p30_2_77 : checkKAll (30) (109) 2 77 (Nat.land 0xc12006020c940821224225 (rangeMask 2 77)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_77 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 2 77)) = 0x2006020c940821224224 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) = 0x20000000000000000004 := by rfl
  have hRem : (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (30))))) = 0x90c305860a4c908864224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_2_77
  refine checkKAll_of_dirs (cs1 := [t_p30_2_77_8,t_p30_2_77_9,t_p30_2_77_10,t_p30_2_77_11,t_p30_2_77_12,t_p30_2_77_13,t_p30_2_77_14]) (aBits := [5,9,14,17,21,24,29,35]) (bBits := [42,44,47,50,51,57,65,66]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_2_77_0 ?_; refine checkKDirList_cons_tree ct_p30_2_77_1 ?_; refine checkKDirList_cons_tree ct_p30_2_77_2 ?_; refine checkKDirList_cons_tree ct_p30_2_77_3 ?_; refine checkKDirList_cons_tree ct_p30_2_77_4 ?_; refine checkKDirList_cons_tree ct_p30_2_77_5_k ?_; refine checkKDirList_cons_tree ct_p30_2_77_6 ?_; refine checkKDirList_cons_tree ct_p30_2_77_7 ?_; rfl
  · refine checkKDirList_cons_tree ct_p30_2_77_8_k ?_; refine checkKDirList_cons_tree ct_p30_2_77_9 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p30_2_77_10 ?_; refine checkKDirList_cons_tree ct_p30_2_77_11 ?_; refine checkKDirList_cons_tree ct_p30_2_77_12 ?_; refine checkKDirList_cons_tree ct_p30_2_77_13 ?_; refine checkKDirList_cons_tree ct_p30_2_77_14_k ?_; rfl

def t_p30_2_80_0 : CertTree := (B 0x5c57504c4847403e 9 (P 0x63605f5e4a) (B 0x5f58 21 (P 0x6b605e56) (B 0x7162 24 (P 0x6d5e59) (B 0 42 (P 0x7e6b) D))))
theorem ct_p30_2_80_0 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 5 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_0 = true := by rfl
def t_p30_2_80_1 : CertTree := (P 0x6360)
theorem ct_p30_2_80_1 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 9 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_1 = true := by rfl
def t_p30_2_80_2 : CertTree := (B 0x5c4743423e 21 (P 0x7d736b64605f56504d4c41) (B 0 5 (B 0x645f5b58534f4b 17 (P 0x6762575554) (P 0x7fab9c85736e61)) (B 0x46 42 (B 0xb8746452c4c186776c56 17 D (B 0x6f 29 D (B 0 47 (P 0x837c75) (B 0 57 D (B 0 65 D (B 0 51 (B 0x57 66 D (B 0 24 (B 0x50 35 (K 0x5b) (K 0x5b)) (B 0x50 35 (K 0x5b) (K 0x5b)))) (B 0x57 24 (B 0x50 35 (B 0x5b 66 (K 0x48) (K 0x48)) (B 0x5b 66 (K 0x48) (K 0x48))) (B 0x50 35 (B 0x5b 66 (K 0x48) (K 0x48)) (B 0x5b 66 (K 0x48) (K 0x48)))))))))) (B 0 24 (B 0xb86e68646259504f4c44 17 D (B 0x60 29 D (B 0 65 D (B 0 47 (B 0x847e7c75 35 (P 0x73) (P 0x5b)) (B 0 51 (B 0x57 66 D (B 0 35 (B 0x5b 57 (K 0x51) (K 0x51)) (B 0x5b 57 (K 0x51) (K 0x51)))) (B 0x57 35 (B 0x5b 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))) (B 0x5b 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))))))))) D))))
theorem ct_p30_2_80_2 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 14 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_2 = true := by rfl
def t_p30_2_80_3 : CertTree := (B 0x6f5c5751484743423e 5 (P 0x64615f5b5855) (B 0x5546 29 (P 0x827e5e5b5849) (B 0xac82736a61 42 (P 0x6754) (P 0x6dc48581))))
theorem ct_p30_2_80_3 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 17 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_3 = true := by rfl
def t_p30_2_80_4 : CertTree := (P 0x876b60)
theorem ct_p30_2_80_4 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 21 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_4 = true := by rfl
private abbrev v_p30_2_80_5 := verifyTree (30) (112) 2 80 22 false (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_80_5l : CertTree := (P 0x53)
theorem ct_p30_2_80_5l : v_p30_2_80_5 25 0x100000000000001000024 0x120020208940821020024 0x800021060a04908800020000 0x800020000000008800020000 [(0x800000000000008000020000,0),(0x20000000000800000000,0)] t_p30_2_80_5l = true := by rfl
def t_p30_2_80_5rl : CertTree := D
theorem ct_p30_2_80_5rl : v_p30_2_80_5 24 0x100000000000001020004 0x100020208940821020004 0x800021040a04108800020000 0x800020000000008800020000 [(0x800000000000008000020000,0),(0x20000000000800000000,0)] t_p30_2_80_5rl = true := by rfl
def t_p30_2_80_5rr : CertTree := (B 0 47 (B 0x85847e7c 35 (P 0x7d) (P 0x5b)) (B 0x84 29 (B 0x55 44 D (B 0 42 (B 0x60 57 D (B 0 35 (B 0x5b 51 (K 0x57) (K 0x57)) (B 0x5b 51 (K 0x57) (K 0x57)))) (B 0x60 35 (B 0x5b 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51))) (B 0x5b 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51)))))) (B 0x55 42 (B 0x60 57 D (B 0 35 (B 0x5b 44 (B 0x5e 51 (K 0x57) (K 0x57)) (B 0x5e 51 (K 0x57) (K 0x57))) (B 0x5b 44 (B 0x5e 51 (K 0x57) (K 0x57)) (B 0x5e 51 (K 0x57) (K 0x57))))) (B 0x60 35 (B 0x5b 44 (B 0x5e 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51))) (B 0x5e 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51)))) (B 0x5b 44 (B 0x5e 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51))) (B 0x5e 51 (B 0x57 57 (K 0x51) (K 0x51)) (B 0x57 57 (K 0x51) (K 0x51))))))))
theorem ct_p30_2_80_5rr : v_p30_2_80_5 24 0x100000000000001000004 0x100020208940821000004 0x800021040a04108800020000 0x800020000000008800020000 [(0x800000000000008000020000,0),(0x20000000000800000000,0)] t_p30_2_80_5rr = true := by rfl
def t_p30_2_80_5r : CertTree := (B 0x6e58 17 t_p30_2_80_5rl t_p30_2_80_5rr)
theorem ct_p30_2_80_5r : v_p30_2_80_5 25 0x100000000000001000004 0x120020208940821020004 0x800021060a04908800020000 0x800020000000008800020000 [(0x800000000000008000020000,0),(0x20000000000800000000,0)] t_p30_2_80_5r = true :=
  verifyTree_B (Pr1 := 0x100000000000001000004) (Pc1 := 0x100020208940821020004) (rem1 := 0x800021060a04908800020000) (m1 := 0x800020000000008800020000) (c1 := [(0x800000000000008000020000,0),(0x20000000000800000000,0)]) (r2 := 0x800021040a04108800020000) (m2 := 0x800020000000008800020000) (c2 := [(0x800000000000008000020000,0),(0x20000000000800000000,0)]) rfl rfl rfl ct_p30_2_80_5rl ct_p30_2_80_5rr
def t_p30_2_80_5 : CertTree := (B 0x685c59 5 t_p30_2_80_5l t_p30_2_80_5r)
theorem ct_p30_2_80_5 : v_p30_2_80_5 26 0x100000000000001000004 0x120020208940821020024 0x804021860a0c908804020000 0x804020000000008804020000 [(0x800000000000008000020000,0),(0x20000000000800000000,0),(0x4000000000000004000000,0)] t_p30_2_80_5 = true :=
  verifyTree_B (Pr1 := 0x100000000000001000004) (Pc1 := 0x120020208940821020024) (rem1 := 0x804021860a0c908804020000) (m1 := 0x804020000000008804020000) (c1 := [(0x800000000000008000020000,0),(0x20000000000800000000,0),(0x4000000000000004000000,0)]) (r2 := 0x800021060a04908800020000) (m2 := 0x800020000000008800020000) (c2 := [(0x800000000000008000020000,0),(0x20000000000800000000,0)]) rfl rfl rfl ct_p30_2_80_5l ct_p30_2_80_5r
theorem ct_p30_2_80_5_k : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 24 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x100000000000001000004) (Pc2 := 0x120020208940821020024) (r2 := 0xa0190c225860a0c908864224820) (m2 := 0) (c2 := []) (r3 := 0x804021860a0c908804020000) (m3 := 0x804020000000008804020000) (c3 := [(0x800000000000008000020000,0),(0x20000000000800000000,0),(0x4000000000000004000000,0)]) rfl rfl rfl ct_p30_2_80_5
def t_p30_2_80_6 : CertTree := (B 0x735f5c 42 (B 0x7e62 5 (P 0x58) (B 0 44 D (B 0x745e 17 D (B 0 47 (P 0x76) (B 0 35 (B 0x5b 51 (K 0x57) (K 0x57)) (B 0x5b 51 (K 0x57) (K 0x57))))))) D)
theorem ct_p30_2_80_6 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_6 = true := by rfl
def t_p30_2_80_7 : CertTree := (B 0xb5a9a0736a5f5c57555150 42 (B 0x60 44 (K 0x5e) (K 0x5e)) D)
theorem ct_p30_2_80_7 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 35 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_2_80_7 = true := by rfl
private abbrev v_p30_2_80_8 := verifyTree (30) (112) 2 80 38 true (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_80_8 : CertTree := (B 0x7e7269 5 (P 0x63) (B 0 17 D (B 0 35 (P 0x81) (K 0))))
theorem ct_p30_2_80_8 : v_p30_2_80_8 26 0x100000000040000000004 0x120020000840800020024 0x804020020200800804020000 0x804020020200800804020000 [(0x800000000200000000020000,0),(0x20000800000000000,0),(0x20000000000800000000,0),(0x4000000000000004000000,0)] t_p30_2_80_8 = true := by rfl
theorem ct_p30_2_80_8_k : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_8 = true :=
  checkOneKTree_of_verify (Pr2 := 0x100000000040000000004) (Pc2 := 0x120020000840800020024) (r2 := 0xa0190c224860a4c908864224820) (m2 := 0) (c2 := []) (r3 := 0x804020020200800804020000) (m3 := 0x804020020200800804020000) (c3 := [(0x800000000200000000020000,0),(0x20000800000000000,0),(0x20000000000800000000,0),(0x4000000000000004000000,0)]) rfl rfl rfl ct_p30_2_80_8
def t_p30_2_80_9 : CertTree := (B 0x5f5c57 42 (B 0x7c70696054 5 (P 0x61) (B 0 17 D (B 0 35 (P 0x7f) (K 0)))) D)
theorem ct_p30_2_80_9 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_9 = true := by rfl
def t_p30_2_80_10 : CertTree := (P 0x7c73706a5f5c57555150)
theorem ct_p30_2_80_10 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 47 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_10 = true := by rfl
def t_p30_2_80_11 : CertTree := (B 0x9c7d755f58 42 (B 0x60 5 (P 0x5a) (B 0 17 D (B 0 47 (P 0x837c) (B 0 35 (B 0x5b 44 (K 0x5e) (K 0x5e)) (B 0x5b 44 (K 0x5e) (K 0x5e)))))) D)
theorem ct_p30_2_80_11 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_11 = true := by rfl
def t_p30_2_80_12 : CertTree := (B 0x6f635f5c 42 D D)
theorem ct_p30_2_80_12 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_12 = true := by rfl
def t_p30_2_80_13 : CertTree := (B 0x5c57514c484743423e 5 (P 0x6462615f5b5855) (B 0x5546 21 (P 0x6a605f5e5641) (B 0x737150 29 (P 0x6a5f5e5b5849) (B 0x825e 47 (P 0x4f) (P 0x6d6a5b)))))
theorem ct_p30_2_80_13 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_13 = true := by rfl
def t_p30_2_80_14 : CertTree := (B 0x5c4c 5 (P 0x544b) (B 0x66584f 21 (P 0x56554d) (B 0 65 (P 0x8073716a5f55) (B 0x5f 17 (P 0x615b5552) (B 0x52 47 (P 0x7e7c75) (B 0 51 (P 0x71605b55) (B 0 57 (B 0x7a715a 42 D (B 0 24 (B 0x50 29 (B 0x55 44 D (B 0 35 (K 0x5b) (K 0x5b))) (B 0x55 35 (B 0x5b 44 (K 0x5e) (K 0x5e)) (B 0x5b 44 (K 0x5e) (K 0x5e)))) D)) (B 0x715a51 29 (B 0x55 44 D (B 0 24 (B 0x50 35 (B 0x5b 42 (K 0x60) (K 0x60)) (B 0x5b 42 (K 0x60) (K 0x60))) (B 0x50 42 (B 0x60 35 (K 0x5b) (K 0x5b)) D))) (B 0x55 24 (B 0x50 35 (B 0x5b 42 (B 0x60 44 (K 0x5e) (K 0x5e)) (B 0x60 44 (K 0x5e) (K 0x5e))) (B 0x5b 42 (B 0x60 44 (K 0x5e) (K 0x5e)) (B 0x60 44 (K 0x5e) (K 0x5e)))) (B 0x50 42 (B 0x60 35 (B 0x5b 44 (K 0x5e) (K 0x5e)) (B 0x5b 44 (K 0x5e) (K 0x5e))) D))))))))))
theorem ct_p30_2_80_14 : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 66 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_14 = true := by rfl
private abbrev v_p30_2_80_15 := verifyTree (30) (112) 2 80 3 true (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_2_80_15l : CertTree := (P 0x4948)
theorem ct_p30_2_80_15l : v_p30_2_80_15 25 0x120000000000000020004 0x120060208140821224204 0x904205860a44908824020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15l = true := by rfl
def t_p30_2_80_15rl : CertTree := (P 0x4948)
theorem ct_p30_2_80_15rl : v_p30_2_80_15 24 0x120020000000000000004 0x120060208140821204204 0x904205860a44908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rl = true := by rfl
def t_p30_2_80_15rrl : CertTree := (P 0x62605f5e494841)
theorem ct_p30_2_80_15rrl : v_p30_2_80_15 23 0x120000000000000000204 0x120040208140821204204 0x904205060a44908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrl = true :=
  verifyTree_P (Pr1 := 0x120000000000000000204) (Pc1 := 0x120040208140821204204) (rem1 := 0x904205060a44900024020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p30_2_80_15rrrl : CertTree := (P 0x6b605e5655504d)
theorem ct_p30_2_80_15rrrl : v_p30_2_80_15 22 0x120000000000000200004 0x120040208140821204004 0x904205060a04908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrl = true :=
  verifyTree_P (Pr1 := 0x120000000000000200004) (Pc1 := 0x120040200140821204004) (rem1 := 0x904205060a04908024020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p30_2_80_15rrrrll : CertTree := D
theorem ct_p30_2_80_15rrrrll : v_p30_2_80_15 20 0x120000000000020004004 0x120040208040821004004 0x900201060a04008020020000 0x900000020800000020020000 [(0x20800000000000000,0),(0x900000000000000020020000,0)] t_p30_2_80_15rrrrll = true := by rfl
def t_p30_2_80_15rrrrlr : CertTree := (B 0x58 42 (B 0x60 57 D (B 0 51 (B 0x57 66 D (B 0 24 (B 0x50 35 (K 0x5b) (K 0x5b)) (B 0x50 35 (K 0x5b) (K 0x5b)))) (B 0x57 24 (B 0x50 35 (B 0x5b 66 (K 0x48) (K 0x48)) (B 0x5b 66 (K 0x48) (K 0x48))) (B 0x50 35 (B 0x5b 66 (K 0x48) (K 0x48)) (B 0x5b 66 (K 0x48) (K 0x48)))))) (B 0x60 24 (B 0x50 51 (B 0x57 66 D (B 0 35 (B 0x5b 57 (K 0x51) (K 0x51)) (B 0x5b 57 (K 0x51) (K 0x51)))) (B 0x57 35 (B 0x5b 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))) (B 0x5b 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))))) D))
theorem ct_p30_2_80_15rrrrlr : v_p30_2_80_15 20 0x120000000000000004004 0x120040208040801004004 0x900201060a04008020020000 0x900000020800000020020000 [(0x20800000000000000,0),(0x900000000000000020020000,0)] t_p30_2_80_15rrrrlr = true := by rfl
def t_p30_2_80_15rrrrl : CertTree := (B 0x6a64ca4f49 29 t_p30_2_80_15rrrrll t_p30_2_80_15rrrrlr)
theorem ct_p30_2_80_15rrrrl : v_p30_2_80_15 21 0x120000000000000004004 0x120040208140821004004 0x904205060a04908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrrl = true :=
  verifyTree_B (Pr1 := 0x120000000000000004004) (Pc1 := 0x120040208040821004004) (rem1 := 0x904205060a04808024020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (r2 := 0x900201060a04008020020000) (m2 := 0x900000020800000020020000) (c2 := [(0x20800000000000000,0),(0x900000000000000020020000,0)]) rfl rfl rfl ct_p30_2_80_15rrrrll ct_p30_2_80_15rrrrlr
def t_p30_2_80_15rrrrrl : CertTree := (B 0x7355 44 D (B 0 42 (B 0x60 57 D (B 0 51 (B 0x57 66 D (B 0 24 (B 0x50 35 (K 0x5b) (K 0x5b)) (B 0x50 35 (K 0x5b) (K 0x5b)))) (B 0x57 24 (B 0x50 35 (B 0x5b 66 (K 0x48) (K 0x48)) (B 0x5b 66 (K 0x48) (K 0x48))) (B 0x50 35 (B 0x5b 66 (K 0x48) (K 0x48)) (B 0x5b 66 (K 0x48) (K 0x48)))))) (B 0x60 24 (B 0x50 51 (B 0x57 66 D (B 0 35 (B 0x5b 57 (K 0x51) (K 0x51)) (B 0x5b 57 (K 0x51) (K 0x51)))) (B 0x57 35 (B 0x5b 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))) (B 0x5b 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))))) D)))
theorem ct_p30_2_80_15rrrrrl : v_p30_2_80_15 20 0x120000000000020000004 0x120040208140821000004 0x900201060a04908000020000 0x900000020000800000020000 [(0x20000800000000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrrrl = true := by rfl
def t_p30_2_80_15rrrrrrl : CertTree := (B 0x7557 66 D (B 0 42 (B 0x60 57 D (B 0 24 (B 0x50 35 (B 0x5b 44 (K 0x5e) (K 0x5e)) (B 0x5b 44 (K 0x5e) (K 0x5e))) (B 0x50 35 (B 0x5b 44 (K 0x5e) (K 0x5e)) (B 0x5b 44 (K 0x5e) (K 0x5e))))) (B 0x60 24 (B 0x50 35 (B 0x5b 44 (B 0x5e 57 (K 0x51) (K 0x51)) (B 0x5e 57 (K 0x51) (K 0x51))) (B 0x5b 44 (B 0x5e 57 (K 0x51) (K 0x51)) (B 0x5e 57 (K 0x51) (K 0x51)))) D)))
theorem ct_p30_2_80_15rrrrrrl : v_p30_2_80_15 19 0x120000008000000000004 0x120040208140801000004 0x900201060a04808000020000 0x900000020000800000020000 [(0x20000800000000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrrrrl = true := by rfl
def t_p30_2_80_15rrrrrrr : CertTree := (B 0x6d57 42 (B 0x60 57 D (B 0 24 (B 0x50 35 (B 0x5b 44 (B 0x64 66 (K 0x48) (K 0x48)) (B 0x64 66 (K 0x48) (K 0x48))) (B 0x5b 44 (B 0x64 66 (K 0x48) (K 0x48)) (B 0x64 66 (K 0x48) (K 0x48)))) (B 0x50 35 (B 0x5b 44 (B 0x5e 66 (K 0x48) (K 0x48)) (B 0x5e 66 (K 0x48) (K 0x48))) (B 0x5b 44 (B 0x5e 66 (K 0x48) (K 0x48)) (B 0x5e 66 (K 0x48) (K 0x48)))))) (B 0x60 24 (B 0x50 35 (B 0x5b 44 (B 0x64 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))) (B 0x64 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48)))) (B 0x5b 44 (B 0x64 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))) (B 0x64 57 (B 0x51 66 (K 0x48) (K 0x48)) (B 0x51 66 (K 0x48) (K 0x48))))) D))
theorem ct_p30_2_80_15rrrrrrr : v_p30_2_80_15 19 0x120000000000000000004 0x120040200140801000004 0x900201060a04808000020000 0x900000020000800000020000 [(0x20000800000000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrrrrr = true := by rfl
def t_p30_2_80_15rrrrrr : CertTree := (B 0x55 51 t_p30_2_80_15rrrrrrl t_p30_2_80_15rrrrrrr)
theorem ct_p30_2_80_15rrrrrr : v_p30_2_80_15 20 0x120000000000000000004 0x120040208140801000004 0x900201060a04908000020000 0x900000020000800000020000 [(0x20000800000000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrrrr = true :=
  verifyTree_B (Pr1 := 0x120000000000000000004) (Pc1 := 0x120040208140801000004) (rem1 := 0x900201060a04908000020000) (m1 := 0x900000020000800000020000) (c1 := [(0x20000800000000000,0),(0x900000000000000000020000,0)]) (r2 := 0x900201060a04808000020000) (m2 := 0x900000020000800000020000) (c2 := [(0x20000800000000000,0),(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15rrrrrrl ct_p30_2_80_15rrrrrrr
def t_p30_2_80_15rrrrr : CertTree := (B 0x6a4f4946 29 t_p30_2_80_15rrrrrl t_p30_2_80_15rrrrrr)
theorem ct_p30_2_80_15rrrrr : v_p30_2_80_15 21 0x120000000000000000004 0x120040208140821000004 0x904205060a04908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrrr = true :=
  verifyTree_B (Pr1 := 0x120000000000000000004) (Pc1 := 0x120040208140821000004) (rem1 := 0x904205060a04908024020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (r2 := 0x900201060a04908000020000) (m2 := 0x900000020000800000020000) (c2 := [(0x20000800000000000,0),(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15rrrrrl ct_p30_2_80_15rrrrrr
def t_p30_2_80_15rrrr : CertTree := (B 0 14 t_p30_2_80_15rrrrl t_p30_2_80_15rrrrr)
theorem ct_p30_2_80_15rrrr : v_p30_2_80_15 22 0x120000000000000000004 0x120040208140821004004 0x904205060a04908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrrr = true :=
  verifyTree_B (Pr1 := 0x120000000000000000004) (Pc1 := 0x120040208140821004004) (rem1 := 0x904205060a04908024020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (r2 := 0x904205060a04908024020000) (m2 := 0x904000000000000004020000) (c2 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15rrrrl ct_p30_2_80_15rrrrr
def t_p30_2_80_15rrr : CertTree := (B 0x5f 21 t_p30_2_80_15rrrl t_p30_2_80_15rrrr)
theorem ct_p30_2_80_15rrr : v_p30_2_80_15 23 0x120000000000000000004 0x120040208140821204004 0x904205060a44908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rrr = true :=
  verifyTree_B (Pr1 := 0x120000000000000000004) (Pc1 := 0x120040208140821204004) (rem1 := 0x904205060a44908024020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (r2 := 0x904205060a04908024020000) (m2 := 0x904000000000000004020000) (c2 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15rrrl ct_p30_2_80_15rrrr
def t_p30_2_80_15rr : CertTree := (B 0x52 9 t_p30_2_80_15rrl t_p30_2_80_15rrr)
theorem ct_p30_2_80_15rr : v_p30_2_80_15 24 0x120000000000000000004 0x120040208140821204204 0x904205860a44908024020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15rr = true :=
  verifyTree_B (Pr1 := 0x120000000000000000004) (Pc1 := 0x120040208140821204204) (rem1 := 0x904205860a44908024020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (r2 := 0x904205060a44908024020000) (m2 := 0x904000000000000004020000) (c2 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15rrl ct_p30_2_80_15rrr
def t_p30_2_80_15r : CertTree := (B 0x4c 65 t_p30_2_80_15rl t_p30_2_80_15rr)
theorem ct_p30_2_80_15r : v_p30_2_80_15 25 0x120000000000000000004 0x120060208140821204204 0x904205860a44908824020000 0x904000000000000004020000 [(0x4000000000000004000000,0),(0x900000000000000000020000,0)] t_p30_2_80_15r = true :=
  verifyTree_B (Pr1 := 0x120000000000000000004) (Pc1 := 0x120060208140821204204) (rem1 := 0x904205860a44908824020000) (m1 := 0x904000000000000004020000) (c1 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) (r2 := 0x904205860a44908024020000) (m2 := 0x904000000000000004020000) (c2 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15rl ct_p30_2_80_15rr
def t_p30_2_80_15 : CertTree := (B 0x5c4743423e 17 t_p30_2_80_15l t_p30_2_80_15r)
theorem ct_p30_2_80_15 : v_p30_2_80_15 26 0x120000000000000000004 0x120060208140821224204 0x90c205860a4c908864220000 0x900000000000000000020000 [(0x900000000000000000020000,0)] t_p30_2_80_15 = true :=
  verifyTree_B (Pr1 := 0x120000000000000000004) (Pc1 := 0x120060208140821224204) (rem1 := 0x90c205860a4c908864220000) (m1 := 0x900000000000000000020000) (c1 := [(0x900000000000000000020000,0)]) (r2 := 0x904205860a44908824020000) (m2 := 0x904000000000000004020000) (c2 := [(0x4000000000000004000000,0),(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15l ct_p30_2_80_15r
theorem ct_p30_2_80_15_k : checkOneKTree (30) (112) 2 80 0x12006020c940821224224 0x100000000000000000004 0xa0190c225860a4c908864224820 77 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_2_80_15 = true :=
  checkOneKTree_of_verify (Pr2 := 0x120000000000000000004) (Pc2 := 0x120060208140821224204) (r2 := 0x20190c205860a4c908864224820) (m2 := 0) (c2 := []) (r3 := 0x90c205860a4c908864220000) (m3 := 0x900000000000000000020000) (c3 := [(0x900000000000000000020000,0)]) rfl rfl rfl ct_p30_2_80_15
def hp1Cert_p30_2_80 : List CertTree := [t_p30_2_80_0,t_p30_2_80_1,t_p30_2_80_2,t_p30_2_80_3,t_p30_2_80_4,t_p30_2_80_5,t_p30_2_80_6,t_p30_2_80_7,t_p30_2_80_8,t_p30_2_80_9,t_p30_2_80_10,t_p30_2_80_11,t_p30_2_80_12,t_p30_2_80_13,t_p30_2_80_14,t_p30_2_80_15]

theorem checkHp1_p30_2_80 : checkKAll (30) (112) 2 80 (Nat.land 0xc12006020c940821224225 (rangeMask 2 80)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_80 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 2 80)) = 0x12006020c940821224224 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) = 0x100000000000000000004 := by rfl
  have hRem : (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (30))))) = 0xa0190c225860a4c908864224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_2_80
  refine checkKAll_of_dirs (cs1 := [t_p30_2_80_8,t_p30_2_80_9,t_p30_2_80_10,t_p30_2_80_11,t_p30_2_80_12,t_p30_2_80_13,t_p30_2_80_14,t_p30_2_80_15]) (aBits := [5,9,14,17,21,24,29,35]) (bBits := [42,44,47,50,51,57,65,66,77]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_2_80_0 ?_; refine checkKDirList_cons_tree ct_p30_2_80_1 ?_; refine checkKDirList_cons_tree ct_p30_2_80_2 ?_; refine checkKDirList_cons_tree ct_p30_2_80_3 ?_; refine checkKDirList_cons_tree ct_p30_2_80_4 ?_; refine checkKDirList_cons_tree ct_p30_2_80_5_k ?_; refine checkKDirList_cons_tree ct_p30_2_80_6 ?_; refine checkKDirList_cons_tree ct_p30_2_80_7 ?_; rfl
  · refine checkKDirList_cons_tree ct_p30_2_80_8_k ?_; refine checkKDirList_cons_tree ct_p30_2_80_9 ?_; refine checkKDirList_cons_tree ct_p30_2_80_10 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p30_2_80_11 ?_; refine checkKDirList_cons_tree ct_p30_2_80_12 ?_; refine checkKDirList_cons_tree ct_p30_2_80_13 ?_; refine checkKDirList_cons_tree ct_p30_2_80_14 ?_; refine checkKDirList_cons_tree ct_p30_2_80_15_k ?_; rfl

def hp1Cert_p30_2_86 : List CertTree :=
[(B 0x403938 57 (P 0x6fbaad7b6c5a574e4b) (B 0x4b 9 (B 0x6059575644424135 17 (P 0x7561) (P 0x747161)) (B 0x59 24 (P 0x706e685c56534acf574544) (B 0 42 (B 0xc1775a 51 (P 0x75605c564a41) (P 0x81806c564acfcb7b6057)) D)))),(B 0x5c5957 21 (P 0x63) (P 0xaa71)),(B 0x5d59574e4a484640 21 (P 0x504f4d41) (B 0x5c41 35 (P 0x73705e5655524f) (B 0x704f 42 (P 0x656256) (B 0x56 24 (P 0x5344) D)))),(B 0x665b59574c4a484640 51 (P 0x6b605c5541) (B 0x60 66 (P 0xa2785142) (B 0x555142 29 (P 0x7649) (B 0xac7c6a49 65 (P 0x43) (P 0x73))))),(B 0x7162605c595751504c4a4846 35 (P 0x614f) (P 0x7b644f)),(B 0x6b665c59574c4a 42 (P 0x6556) D),(B 0x706b665c5957 42 (P 0x56) D),(P 0x5a5957),(P 0x5b5957),(P 0x5e5c5957),(P 0x5f5c5957),(B 0x5c59575655 47 (B 0x8564 29 (P 0x58) (P 0x76)) (P 0x6a64)),(B 0x665c594c4a4846 47 (P 0x6b6a64635b55) (P 0xa27d7855)),(B 0x5957564a48 21 (P 0x625c50) (B 0x6b5c 17 (P 0x5e4c) (B 0 24 (P 0x6553) (B 0 42 (P 0x7765) D)))),(B 0x5c4a47403938 9 (P 0x636059575635) (B 0x59 17 (P 0x7c5756) (B 0x4c 51 (P 0x9087755f57) (B 0x57 66 (P 0xa7a278664842) (B 0x664842 21 (P 0x656241) (B 0x6b 24 (P 0x686544) (B 0 42 (P 0x7a7756) D)))))))]

theorem checkHp1_p30_2_86 : checkKAll (30) (118) 2 86 (Nat.land 0xc12006020c940821224225 (rangeMask 2 86)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_86 = true := by rfl

def hp1Cert_p30_2_87 : List CertTree :=
[(B 0x4e4039 66 (P 0xbbafadaaa7a0845452514f45) (B 0x5148 14 (P 0xafad69665d575554524f) (B 0x694f3c 17 (P 0x605e5d575452) (B 0x66524c3f 29 (P 0x6f6c636057544b) (B 0xad6c 21 (P 0x7875646157544d43) (B 0x43 65 (P 0x6d64615f564d49) (B 0x49 51 (P 0xbc78756157) (B 0x84615754 77 (P 0x7b6d654a) (B 0x3d 44 (P 0x6a605a) (P 0xa3827b)))))))))),(B 0x595756534e4a48403d39 66 (P 0x635f5e4c45) (B 0x6645 35 (B 0xb284706e 51 (P 0x54) (P 0x63)) (P 0xad8451))),(B 0x6f635d5b57 66 (B 0x5e 35 (P 0x6a) (P 0x7f)) (P 0x665e)),(B 0x6657524f4e494840 51 (P 0x636143) (B 0x6361 9 (P 0x7c6762605e534c) (P 0x7c4c))),(P 0x5654524f4e4948),(P 0x64635e5752),(P 0x5e5d),(P 0x5e5d),(P 0x6663605e57),(P 0x615e57),(B 0x66635e524f4e4948 50 (P 0x7a7860554c) (B 0x6055 51 (P 0x6154) (B 0x877854 9 (P 0x534c) (P 0x764c)))),(B 0x57534e48403d 14 (P 0x5e5d) (B 0x4f3c 21 (P 0x645d4d43) (B 0x5243 42 (B 0xb2ad776c5d 9 (P 0x41) (P 0x7b716562)) (P 0x7b72b2aeaba4745d)))),(P 0x63625f5e3e3d39),(B 0x635c5756 14 (P 0xa56f5d) (B 0x5d 21 (P 0x6564) (P 0x6b64)))]

theorem checkHp1_p30_2_87 : checkKAll (30) (119) 2 87 (Nat.land 0xc12006020c940821224225 (rangeMask 2 87)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 87)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 87)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_2_87 = true := by rfl

def hp0Cert_p30_2 : List (List CertTree) := [hp1Cert_p30_2_9,hp1Cert_p30_2_14,hp1Cert_p30_2_17,hp1Cert_p30_2_21,hp1Cert_p30_2_24,hp1Cert_p30_2_29,hp1Cert_p30_2_35,hp1Cert_p30_2_42,hp1Cert_p30_2_44,hp1Cert_p30_2_47,hp1Cert_p30_2_50,hp1Cert_p30_2_51,hp1Cert_p30_2_57,hp1Cert_p30_2_65,hp1Cert_p30_2_66,hp1Cert_p30_2_77,hp1Cert_p30_2_80,hp1Cert_p30_2_86,hp1Cert_p30_2_87]

theorem checkHp0_p30_2 : checkHp0Cert (30) 0xc12006020c940821224225 2 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [5,9,14,17,21,24,29,35,42,44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_2 = true := by
  unfold hp0Cert_p30_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_2_87 ?_
  rfl

def hp1Cert_p30_5_9 : List CertTree :=
[]

theorem checkHp1_p30_5_9 : checkKAll (30) (44) 5 9 (Nat.land 0xc12006020c940821224225 (rangeMask 5 9)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_9 = true := by rfl

def hp1Cert_p30_5_14 : List CertTree :=
[(P 0x81)]

theorem checkHp1_p30_5_14 : checkKAll (30) (49) 5 14 (Nat.land 0xc12006020c940821224225 (rangeMask 5 14)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 14)) (peelOutside (49) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 14)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_14 = true := by rfl

def hp1Cert_p30_5_17 : List CertTree :=
[]

theorem checkHp1_p30_5_17 : checkKAll (30) (52) 5 17 (Nat.land 0xc12006020c940821224225 (rangeMask 5 17)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 17)) (peelOutside (52) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 17)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_17 = true := by rfl

def hp1Cert_p30_5_21 : List CertTree :=
[(P 0x826e),(P 0x847f7d7c756f)]

theorem checkHp1_p30_5_21 : checkKAll (30) (56) 5 21 (Nat.land 0xc12006020c940821224225 (rangeMask 5 21)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 21)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 21)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_21 = true := by rfl

def hp1Cert_p30_5_24 : List CertTree :=
[(P 0x7f7e7c7b7675726d),(P 0x827f7e7d7c7b75706f)]

theorem checkHp1_p30_5_24 : checkKAll (30) (59) 5 24 (Nat.land 0xc12006020c940821224225 (rangeMask 5 24)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_24 = true := by rfl

def hp1Cert_p30_5_29 : List CertTree :=
[(P 0x87867a)]

theorem checkHp1_p30_5_29 : checkKAll (30) (64) 5 29 (Nat.land 0xc12006020c940821224225 (rangeMask 5 29)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_29 = true := by rfl

def hp1Cert_p30_5_42 : List CertTree :=
[(B 0x71706f 17 (P 0x75) (P 0x86)),(B 0x91876964 24 (P 0x806d) (P 0x6c)),(P 0x82737069),(P 0x7a75706f),(X 0x807f7b75706f LeafCert.inExtraK0)]

theorem checkHp1_p30_5_42 : checkKAll (30) (77) 5 42 (Nat.land 0xc12006020c940821224225 (rangeMask 5 42)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_42 = true := by rfl

def hp1Cert_p30_5_44 : List CertTree :=
[(B 0x87868583746d6961 24 (P 0x6e62) D),(P 0x726d),(P 0x86807d746e6d6b6a696763),(P 0x9d9285837c74716a6967)]

theorem checkHp1_p30_5_44 : checkKAll (30) (79) 5 44 (Nat.land 0xc12006020c940821224225 (rangeMask 5 44)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_44 = true := by rfl

def hp1Cert_p30_5_47 : List CertTree :=
[(P 0x8786706a6867666361),(B 0x87806a69615b5a 24 (P 0x6e675f) D),(P 0x837d71706e6c6a696867646361),(B 0x83717069666461605f5b 21 (P 0x65) (P 0x846f6a)),(P 0xb58571696664636261)]

theorem checkHp1_p30_5_47 : checkKAll (30) (82) 5 47 (Nat.land 0xc12006020c940821224225 (rangeMask 5 47)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_47 = true := by rfl

def hp1Cert_p30_5_50 : List CertTree :=
[(B 0x7066 21 (P 0x7d71) (P 0x7e71)),(P 0x91877569666463615c),(B 0x8e86706e6967666463 24 (P 0x68) D),(P 0x7271706e6766),(P 0x6c6968),(P 0x7a777069615d5c),(B 0x6664635c 42 (P 0x6f6e695d) (B 0x7569 24 (P 0x7468) D)),(B 0x7d7066615c 42 (P 0x777169605d5a) (B 0x635a 24 (P 0x746f6e6c68) (B 0x7f6e68 9 (P 0x5956) D)))]

theorem checkHp1_p30_5_50 : checkKAll (30) (85) 5 50 (Nat.land 0xc12006020c940821224225 (rangeMask 5 50)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_50 = true := by rfl

def hp1Cert_p30_5_51 : List CertTree :=
[(P 0x6e),(P 0x877e786f6d6c66),(B 0x867d78757270666361 14 D (B 0x85 24 (P 0x67) D)),(P 0x6c),(P 0xa37e7875706f6c66),(P 0x877875746b66636261),(P 0x787170),(B 0x7d757066635c5a57 9 (P 0x6559) (P 0x838180a28765))]

theorem checkHp1_p30_5_51 : checkKAll (30) (86) 5 51 (Nat.land 0xc12006020c940821224225 (rangeMask 5 51)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_51 = true := by rfl

def hp1Cert_p30_5_57 : List CertTree :=
[(B 0x736e6c53 24 (P 0x7b74) (B 0x9f7b 17 (B 0xaa80 21 (P 0x82) (P 0x6a)) (P 0x86))),(B 0x5d 17 (P 0x726a6967666361605755) (B 0x666160 21 (P 0x6b6a655b) (B 0x87858280736f6a5b 42 D (P 0x76)))),(B 0x75736c66 21 (P 0x7a6a) (P 0x827d6a)),(P 0x7a6f6c6b6a6661605d),(P 0x706f6d6c6a69686160),(B 0x757069666461605d 21 (P 0x6b6a5b) (P 0x7b736f6a5b)),(P 0x74736f),(P 0x757169666461605f5d),(P 0x877a785c),(B 0x78756c605d 14 (P 0x7e6f6a66635e) (B 0x5e 50 (P 0x877d6e615c) (B 0xaf87 42 (P 0x69) (B 0x6f 24 (P 0x7b) D))))]

theorem checkHp1_p30_5_57 : checkKAll (30) (92) 5 57 (Nat.land 0xc12006020c940821224225 (rangeMask 5 57)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_57 = true := by rfl

def hp1Cert_p30_5_65 : List CertTree :=
[(B 0x706e5958 44 D (B 0x6b67 14 (P 0x5b) (B 0x7363 21 (P 0x62) (B 0 29 (B 0x7a6a 17 (B 0 57 (P 0x5e) (P 0x5a)) (P 0x66)) (P 0x7e7a6a))))),(B 0xad857570665f5a58 21 (P 0x7271625654) (B 0x56 51 (P 0x807f786054) (B 0x54 50 (P 0x827f7355) (B 0x6155 24 (P 0x59) (B 0 42 (P 0x5d) D))))),(P 0x72676665646362615f5a),(P 0x6b),(B 0x70666463615f5a 29 (P 0x5e) (P 0x76)),(B 0x6663615f5a 47 (P 0x9a857d7058) (B 0x73706458 21 (P 0x6256) (B 0x56 29 D (B 0x76 42 (P 0x5d) (B 0x69 24 (P 0x59) D))))),(P 0x7472716e666361605f5a56),(B 0x6f6e6c6b5f5d 14 (P 0x5b) (P 0x8673))]

theorem checkHp1_p30_5_65 : checkKAll (30) (100) 5 65 (Nat.land 0xc12006020c940821224225 (rangeMask 5 65)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_65 = true := by rfl

def hp1Cert_p30_5_66 : List CertTree :=
[(P 0x7e7875726f6a6966635e5d57),(B 0x7570665752 24 (P 0x685f58) (B 0x6f58 51 (P 0x9187837e786360) (B 0x786054 14 (P 0x6a69) (B 0x5e 42 (P 0x9e8169) D)))),(P 0x72696665636157),(P 0x7869666362615e),(P 0x72696665636157),(B 0xad78757069666157 50 (P 0x80726e64) (P 0x8272)),(P 0x877e7b726f6966635e5d57),(B 0xb18466574d4c4b48 9 (P 0x585649) (B 0x6e 47 (P 0x806bbaa0767169615251) (B 0x70 51 (P 0x83807e78646356) (B 0x54 17 (P 0x837564605251) (P 0x7f6bba837169615251)))))]

theorem checkHp1_p30_5_66 : checkKAll (30) (101) 5 66 (Nat.land 0xc12006020c940821224225 (rangeMask 5 66)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_66 = true := by rfl

def hp1Cert_p30_5_77 : List CertTree :=
[(B 0x4b4a45 66 (P 0x6663626151504c48) (B 0x70544c 14 (P 0x9f86caada483655e59564f) (B 0x46 51 (P 0x7e787563625b57) (B 0x635b 24 (P 0x876eb6b1ab837469685950) (B 0x5f5950 50 (B 0xa691876158 21 (P 0x71) (P 0x7e71)) (B 0x9f8761 21 (B 0x62 17 (B 0x66 57 (P 0x865a) (B 0x6e5a 29 (P 0x5e) (B 0 42 (P 0x69) (B 0 44 (P 0x67) (B 0 65 (K 0) (P 0x52)))))) (P 0x866e66)) (P 0x7e6e62))))))),(B 0x4f4a45403d3c 66 (P 0x574839) (B 0x544c 57 (P 0x605e5b5a514b42) (B 0x4b 21 (P 0x5c5b5a4d3e) (B 0 51 (P 0x6663625e5b5a575348) (B 0 42 (P 0x6f696362605a5351) (B 0x8769625a53 24 (P 0x5f5e5b5041) D)))))),(B 0xb1757058524c4b4a45403d3c 24 (P 0xaba3857d746f6e685941) (B 0x6f6e41 42 (P 0x69665b5551) D)),(B 0x7068655954504c4b4a45 42 (P 0x696151) (B 0xada37e746e695f53 17 (P 0x4d) (P 0x52))),(B 0x70635a544c4b4a 42 (P 0x7a736f69625f5b51) D),(P 0x6463615f),(B 0xac76706e66635a58544c4b4a 17 (P 0x82) (P 0x73)),(P 0x6e625f5b),(B 0xb17058524d4c4b4a45403d3c 51 (P 0x605b555448) (B 0xa27554 50 (P 0xbbb5ad7f66646149) (B 0x73716149 21 (P 0x563e) (B 0x66 29 (B 0xb28582 24 (P 0x41) (B 0 42 (P 0x51) D)) (P 0x766a5e)))))]

theorem checkHp1_p30_5_77 : checkKAll (30) (112) 5 77 (Nat.land 0xc12006020c940821224225 (rangeMask 5 77)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_77 = true := by rfl

def hp1Cert_p30_5_80 : List CertTree :=
[(P 0x666261),(B 0x5c5a5850 17 D (B 0x615b52 24 (P 0x59) (B 0xac7162 42 (P 0x6b) D))),(B 0x85706f6761605f5c5b5a 29 D (P 0x6d)),(P 0x826462615f5c5b5a58),(P 0x716962615f5c5b58),(B 0x625c5a4c4b 14 D (B 0xb55e 9 (P 0x59) (P 0x6a5f)))]

theorem checkHp1_p30_5_80 : checkKAll (30) (115) 5 80 (Nat.land 0xc12006020c940821224225 (rangeMask 5 80)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_80 = true := by rfl

def t_p30_5_86_0 : CertTree := (B 0x5954534f4b4544 80 (P 0x665c5b5a584743) (B 0x5c4c43 65 (P 0xaa6b5a) (B 0x5652 17 (P 0x66615b5a49) (B 0 77 (P 0xa271615f5a4a) (B 0x6e5f 42 (P 0x7769) (P 0x8669))))))
theorem ct_p30_5_86_0 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 9 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_5_86_0 = true := by rfl
def t_p30_5_86_1 : CertTree := (B 0x4645403c373433 21 (P 0x65625c35) (B 0x41 47 (P 0x614f31) (B 0x4f 51 (P 0x78755c48) (B 0x5b 24 (P 0x7fb1a3a275746c68655d5654534438) (B 0x5c38 42 (B 0xbbad867771706c564a 17 (P 0xb6856f6631) (P 0x757331)) D)))))
theorem ct_p30_5_86_1 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 14 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_5_86_1 = true := by rfl
def t_p30_5_86_2 : CertTree := (B 0x75403c33 14 (P 0x76736f6761605b5a5952) (B 0 21 (P 0x86716664625f5c5954504f4d4c4b434135) (B 0 66 (P 0x969285846b5c59514f4c4b4a45434139) (B 0x705745 51 (P 0xb1a5837e7d7866635c59544c48) (B 0x6654 57 (P 0x6c615e5d5b59524e4c4a4342) (B 0xb48759 42 (P 0x746c615e5d514a) (B 0x864a 24 (P 0x62615e5352444338) D)))))))
theorem ct_p30_5_86_2 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 17 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_5_86_2 = true := by rfl
def t_p30_5_86_3 : CertTree := (B 0x62b175615c5a595452504f4d4c4b43 66 (P 0xa27e786945) (P 0x7e45))
theorem ct_p30_5_86_3 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 21 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_5_86_3 = true := by rfl
def t_p30_5_86_4 : CertTree := (B 0x504544403c 51 (P 0x514f48) (B 0 66 (P 0x4239) (B 0 65 (P 0x69615c564f433a) (B 0x5643 44 (P 0x706d6563c5bdb5aea87d6b5441) (B 0x6b 57 (B 0xa6866f62615d4f4c4b42 14 D (P 0x7e7d644a)) (B 0x7d757470624b 42 (B 0x80775f5c5a5351 14 (P 0x4a) (B 0x6e 29 D (B 0x7a 47 (P 0x55) (B 0 50 (P 0x52) (X 0 LeafCert.inExtraK0))))) (P 0x877e6e635a53)))))))
theorem ct_p30_5_86_4 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 24 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_5_86_4 = true := by rfl
def t_p30_5_86_5 : CertTree := (B 0x6645434140 42 (B 0xb67b77695d564a 14 (P 0x63544c46) (P 0x514b46)) D)
theorem ct_p30_5_86_5 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_5_86_5 = true := by rfl
def t_p30_5_86_6 : CertTree := (P 0x5d5c5a59514b)
theorem ct_p30_5_86_6 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_5_86_6 = true := by rfl
def t_p30_5_86_7 : CertTree := (B 0x87615c5954 42 (P 0x5d5653) D)
theorem ct_p30_5_86_7 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 50 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_5_86_7 = true := by rfl
def t_p30_5_86_8 : CertTree := (P 0x5f5c5a59)
theorem ct_p30_5_86_8 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_5_86_8 = true := by rfl
def t_p30_5_86_9 : CertTree := (P 0xaea5716f59564f4e4c)
theorem ct_p30_5_86_9 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_5_86_9 = true := by rfl
def t_p30_5_86_10 : CertTree := (B 0x6b6961594f4a45 42 (P 0x655c5a53) D)
theorem ct_p30_5_86_10 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_5_86_10 = true := by rfl
def t_p30_5_86_11 : CertTree := (B 0x846966615c5952514f4c4b4a 47 (P 0xba857e7d6f) (P 0xa27e7d))
theorem ct_p30_5_86_11 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 66 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_5_86_11 = true := by rfl
def t_p30_5_86_12 : CertTree := (B 0x4b43403c373433 57 (P 0x676442) (B 0x5a59 66 (P 0x67645c39) (B 0x7045 51 (P 0x67645c48) (B 0x8754 24 (P 0x67645c38) (B 0x75635641 42 (P 0x67644a) D)))))
theorem ct_p30_5_86_12 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 77 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_5_86_12 = true := by rfl
def t_p30_5_86_13 : CertTree := (B 0xaf705c59564f4b4a45 66 (P 0x6351) (B 0x54 57 (P 0x716c5d5a) (B 0x5a 65 (P 0x64) (B 0x52 21 (P 0x5f4d) (B 0 24 (P 0x6250) (B 0 42 (P 0x7462) D))))))
theorem ct_p30_5_86_13 : checkOneKTree (30) (121) 5 86 0x412006020c940821224220 0x4000000000000000000020 0xa04a01908325860a4c908164224804 80 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_5_86_13 = true := by rfl
def hp1Cert_p30_5_86 : List CertTree := [t_p30_5_86_0,t_p30_5_86_1,t_p30_5_86_2,t_p30_5_86_3,t_p30_5_86_4,t_p30_5_86_5,t_p30_5_86_6,t_p30_5_86_7,t_p30_5_86_8,t_p30_5_86_9,t_p30_5_86_10,t_p30_5_86_11,t_p30_5_86_12,t_p30_5_86_13]

theorem checkHp1_p30_5_86 : checkKAll (30) (121) 5 86 (Nat.land 0xc12006020c940821224225 (rangeMask 5 86)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_86 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 5 86)) = 0x412006020c940821224220 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) = 0x4000000000000000000020 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (30))))) = 0xa04a01908325860a4c908164224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_5_86
  refine checkKAll_of_dirs (cs1 := [t_p30_5_86_7,t_p30_5_86_8,t_p30_5_86_9,t_p30_5_86_10,t_p30_5_86_11,t_p30_5_86_12,t_p30_5_86_13]) (aBits := [9,14,17,21,24,29,35,42,44]) (bBits := [47,50,51,57,65,66,77,80]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_5_86_0 ?_; refine checkKDirList_cons_tree ct_p30_5_86_1 ?_; refine checkKDirList_cons_tree ct_p30_5_86_2 ?_; refine checkKDirList_cons_tree ct_p30_5_86_3 ?_; refine checkKDirList_cons_tree ct_p30_5_86_4 ?_; refine checkKDirList_cons_tree ct_p30_5_86_5 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p30_5_86_6 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p30_5_86_7 ?_; refine checkKDirList_cons_tree ct_p30_5_86_8 ?_; refine checkKDirList_cons_tree ct_p30_5_86_9 ?_; refine checkKDirList_cons_tree ct_p30_5_86_10 ?_; refine checkKDirList_cons_tree ct_p30_5_86_11 ?_; refine checkKDirList_cons_tree ct_p30_5_86_12 ?_; refine checkKDirList_cons_tree ct_p30_5_86_13 ?_; rfl

def hp1Cert_p30_5_87 : List CertTree :=
[(B 0xd0534e4442 17 (P 0x605a5948) (B 0x3f 66 (P 0x6663615948) (B 0x51 21 (P 0x6663615a504c4b) (B 0x4c 47 (P 0xb1ad848375686659554a3d) (B 0x66 80 (P 0x433a) (B 0x59544fc6ba7e 77 (B 0x655f3d 14 (P 0x7c635e5d5a3c) (P 0x7b746e635d3c)) (P 0x85826e655f553d))))))),(B 0x5a4f454240 17 (P 0x7269676661605d5b54524c4b) (B 0x4c3f 66 (P 0x75726c6966615d5b5452514b48) (B 0x6651 77 (P 0xafa37c5f5d534a3d) (B 0x553d 24 (P 0x615e595346) (B 0x5e46 42 (P 0x75706c6954) D))))),(P 0x726f696661605d5b5a54524f4e),(P 0x5c5b5a5855504e),(P 0x625d5b5a5955534f4e4c),(B 0xbc7e7b76736c5552514f4e4c 42 (P 0x70) D),(P 0x60),(P 0x5e),(P 0x635d),(B 0x7a73716e6b5f565552514f4e4c 29 (P 0x766c) (P 0x6c54)),(B 0x70665d5b 42 (P 0x69) D),(B 0x5fc4bf845d534e4a4240 17 D (P 0x856654523f)),(P 0x6362615c),(B 0x5a4e4b423f 14 (P 0x6b66635d5c5645) (B 0x5d 17 (P 0x605c5648) (B 0x726f49 66 (P 0x6b66635c56) (B 0x51 65 (P 0x69665c56) (B 0x5c5652 9 (P 0xa78659584441) (B 0x584140 51 (P 0x696360) (P 0xa783)))))))]

theorem checkHp1_p30_5_87 : checkKAll (30) (122) 5 87 (Nat.land 0xc12006020c940821224225 (rangeMask 5 87)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 87)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 87)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_5_87 = true := by rfl

def hp0Cert_p30_5 : List (List CertTree) := [hp1Cert_p30_5_9,hp1Cert_p30_5_14,hp1Cert_p30_5_17,hp1Cert_p30_5_21,hp1Cert_p30_5_24,hp1Cert_p30_5_29,hp1Cert_p30_5_42,hp1Cert_p30_5_44,hp1Cert_p30_5_47,hp1Cert_p30_5_50,hp1Cert_p30_5_51,hp1Cert_p30_5_57,hp1Cert_p30_5_65,hp1Cert_p30_5_66,hp1Cert_p30_5_77,hp1Cert_p30_5_80,hp1Cert_p30_5_86,hp1Cert_p30_5_87]

theorem checkHp0_p30_5 : checkHp0Cert (30) 0xc12006020c940821224225 5 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [9,14,17,21,24,29,35,42,44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_5 = true := by
  unfold hp0Cert_p30_5
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_29 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_5_87 ?_
  rfl

def hp1Cert_p30_9_14 : List CertTree :=
[]

theorem checkHp1_p30_9_14 : checkKAll (30) (53) 9 14 (Nat.land 0xc12006020c940821224225 (rangeMask 9 14)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_14 = true := by rfl

def hp1Cert_p30_9_17 : List CertTree :=
[(P 0x878685836f6e)]

theorem checkHp1_p30_9_17 : checkKAll (30) (56) 9 17 (Nat.land 0xc12006020c940821224225 (rangeMask 9 17)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_17 = true := by rfl

def hp1Cert_p30_9_21 : List CertTree :=
[]

theorem checkHp1_p30_9_21 : checkKAll (30) (60) 9 21 (Nat.land 0xc12006020c940821224225 (rangeMask 9 21)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (peelOutside (60) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_21 = true := by rfl

def hp1Cert_p30_9_29 : List CertTree :=
[(P 0x807f7c7a),(P 0x7b7a)]

theorem checkHp1_p30_9_29 : checkKAll (30) (68) 9 29 (Nat.land 0xc12006020c940821224225 (rangeMask 9 29)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_29 = true := by rfl

def hp1Cert_p30_9_35 : List CertTree :=
[(P 0x75746665),(P 0x7b7a7471706e6c6b61)]

theorem checkHp1_p30_9_35 : checkKAll (30) (74) 9 35 (Nat.land 0xc12006020c940821224225 (rangeMask 9 35)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_35 = true := by rfl

def hp1Cert_p30_9_42 : List CertTree :=
[(P 0x7d),(P 0x7b)]

theorem checkHp1_p30_9_42 : checkKAll (30) (81) 9 42 (Nat.land 0xc12006020c940821224225 (rangeMask 9 42)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_42 = true := by rfl

def hp1Cert_p30_9_44 : List CertTree :=
[(P 0x757371706e6b6665645f),(P 0x7271706e6c6b6a63625f),(P 0x7271706e6c6b6a63625f),(P 0x7871706e6b6965626159)]

theorem checkHp1_p30_9_44 : checkKAll (30) (83) 9 44 (Nat.land 0xc12006020c940821224225 (rangeMask 9 44)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_44 = true := by rfl

def hp1Cert_p30_9_47 : List CertTree :=
[(P 0x807c726f6d6c6a686765),(P 0x868483807d7574736e6865645f),(P 0x83807e7d746e6d6866655f),(P 0x6c),(P 0x8f868483807d7874736e6865645f),(P 0x69686765),(B 0x867d6e6865625f5e 35 (P 0x787370) (B 0x8070 21 (P 0x7364) (P 0x7b64)))]

theorem checkHp1_p30_9_47 : checkKAll (30) (86) 9 47 (Nat.land 0xc12006020c940821224225 (rangeMask 9 47)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_47 = true := by rfl

def hp1Cert_p30_9_50 : List CertTree :=
[(B 0x6f6c 21 (B 0x71 17 D (B 0 24 (P 0x80) (B 0 29 D (B 0 35 D (B 0 42 (P 0x6d) (K 0)))))) (P 0x7d71)),(P 0x7573726f),(B 0x87757165615f5956 17 (B 0x7674736c6766 24 D (B 0 29 (B 0 35 D (K 0)) (P 0x5d))) (P 0x807d7366)),(P 0x72716a63615f5c59),(P 0x72716a63615c59),(P 0x867673726f),(B 0x958683807d7a716b65615f5c595352 35 (P 0x696764) (P 0x6c64)),(B 0x7d7a7468655f5c5956 21 (B 0x87 24 (P 0xa7a19b928f8684838078) (P 0x66)) (P 0x98877555))]

theorem checkHp1_p30_9_50 : checkKAll (30) (89) 9 50 (Nat.land 0xc12006020c940821224225 (rangeMask 9 50)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_50 = true := by rfl

def hp1Cert_p30_9_57 : List CertTree :=
[(P 0x7d9f7b736f6e),(P 0x826f6e6c),(P 0x736f6e),(P 0x736f6e),(P 0x7b736f6c)]

theorem checkHp1_p30_9_57 : checkKAll (30) (96) 9 57 (Nat.land 0xc12006020c940821224225 (rangeMask 9 57)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_57 = true := by rfl

def hp1Cert_p30_9_65 : List CertTree :=
[(P 0x7d736f6e6c6b675d),(P 0x6660),(P 0x7574716e65625956),(P 0x9e847a7674716e656459),(P 0x6e6c),(P 0x6c6b65),(P 0x9392807a73716e6b6864),(B 0xa98776716e656459 17 (P 0x7573) (P 0x807d7a73)),(P 0x8078756e6766),(P 0x867b736e6c6760)]

theorem checkHp1_p30_9_65 : checkKAll (30) (104) 9 65 (Nat.land 0xc12006020c940821224225 (rangeMask 9 65)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_65 = true := by rfl

def hp1Cert_p30_9_66 : List CertTree :=
[]

theorem checkHp1_p30_9_66 : checkKAll (30) (105) 9 66 (Nat.land 0xc12006020c940821224225 (rangeMask 9 66)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_66 = true := by rfl

def hp1Cert_p30_9_77 : List CertTree :=
[(B 0x4e4a 24 (P 0x7b6e6d65635ec1bcbab38374685950) (B 0x5f5950 66 (P 0x5554514c) (B 0xc1a48358544c 57 (P 0x7da29f7b6f635a) (B 0xa26f63 42 (P 0xae807772) (B 0x72 21 (B 0x7d7162 17 D (B 0 29 D (B 0 35 D (B 0 50 (B 0 65 (K 0) (P 0x56)) (P 0x65))))) (P 0x8a87)))))),(B 0x7565595652514f4a 66 (P 0x544c) (P 0x7db89e746d6766605e574c)),(B 0x716e625f5b58 35 (P 0x7064) (B 0x6764 24 (P 0x5e) (B 0x59 50 (P 0x6a65) (B 0x73 29 (P 0x7e) (B 0x6a 57 (P 0x5e) (P 0x7a)))))),(B 0xb1a36e65bab29c84836859504f4c4a49 35 (P 0xa99f7d70) (B 0 51 (P 0x635b51) (B 0x7d5b 29 (P 0x6c) (P 0x7b76)))),(P 0x6e6c6763625f),(P 0xa584827f78746e67635f),(P 0x8580706d6c655a59),(P 0x8380706d6c655a59),(P 0x67),(P 0x75746e67635f),(P 0x6e6c6763625f),(B 0x716e625f5b58 51 (P 0x7664) (B 0x6764 50 (P 0x827873) (P 0x9a8773))),(P 0x57544f)]

theorem checkHp1_p30_9_77 : checkKAll (30) (116) 9 77 (Nat.land 0xc12006020c940821224225 (rangeMask 9 77)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 77)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 77)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_77 = true := by rfl

def hp1Cert_p30_9_80 : List CertTree :=
[(P 0x65),(B 0x8674716b65625f5956534a4744434140 66 (P 0x39) (P 0x66)),(P 0x9e8381807d7a74716e6b65625f5c5956534a494746444341403e),(P 0x5d5c5951),(P 0x5d5c5951),(P 0xada983817d7a716e6b6564625f5c5956534a47464443403e),(B 0x65625f5c59564f3d31 24 (P 0x7a74716e6b) (B 0x745e 44 (P 0x6c6b64) (B 0x83 14 (P 0x6a) (P 0x64))))]

theorem checkHp1_p30_9_80 : checkKAll (30) (119) 9 80 (Nat.land 0xc12006020c940821224225 (rangeMask 9 80)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 80)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 80)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_80 = true := by rfl

def hp1Cert_p30_9_86 : List CertTree :=
[(B 0x6f6c5d595453524e 65 D (B 0x56 17 (P 0x49) (B 0 21 (P 0x4d) (B 0 35 D (B 0 80 (P 0x47) (B 0x5b 24 (B 0x7d745f50 47 (P 0x67) (P 0x84)) (P 0x7d735f50))))))),(P 0x6d666461514f),(B 0x837e6e5f5c5958535250 47 (P 0x67) (P 0x7d7c)),(P 0xa27e635f5c5958),(P 0x716c5f),(B 0x6e6b5e5c595856 50 D (B 0x7364 29 D (B 0 42 (P 0x61) (B 0 47 (P 0x66) (B 0 44 (B 0 51 (P 0x6a) (P 0x63)) (P 0x7f)))))),(P 0x69635f5c5958),(B 0x5f5c595652504a 21 (P 0x5b4c) (P 0x93847662)),(B 0x5c5956535247 17 (P 0x6f6664615748) (B 0 42 (P 0x9695867761) (B 0 47 (P 0x757067665f5849) (B 0 24 (P 0x837e7c) (B 0 77 (P 0x65b2b1ac7d74675849) (P 0xa2a07d675f5e584f49))))))]

theorem checkHp1_p30_9_86 : checkKAll (30) (125) 9 86 (Nat.land 0xc12006020c940821224225 (rangeMask 9 86)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 86)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 86)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_86 = true := by rfl

def hp1Cert_p30_9_87 : List CertTree :=
[(B 0x5345444240 17 (P 0xa18375665d59564f4a483f) (B 0x3f 47 (P 0x866a65bcbbbab2ad83756659504a41) (B 0x5d 42 (P 0xafa19f86776c) (B 0x6c6758c0bfa186 29 (P 0x6e6dbcb1ad8172) (P 0x7d6eb1726354))))),(B 0x75665d5956534f4e4a4845444240 44 (P 0x5a) (P 0x83)),(P 0x736e6c5f5e5d5b5958535150),(B 0x6c5f5e5b5958 47 (P 0x66) (P 0xa27e)),(P 0x71675e5956555453),(P 0xa6866d675e59),(P 0x635f5e),(P 0x615e),(P 0x6c5e5d5b5958),(B 0x5d4e4a454442 24 (P 0x68675f595851504f46) (B 0x5f59504f 35 (B 0x846e6751 29 (P 0x5a58544b) (P 0x7872716c54)) (P 0x7bbcb2ada49c846751))),(P 0x63),(B 0x5953514e4442 17 (P 0x605b48) (B 0x58 65 (P 0x695b) (B 0x56 21 (P 0x695b4d) (B 0 80 (P 0x69655f5b47) (B 0x5c 14 (P 0x836f5d45) (B 0x5d45 24 (P 0x836c504f) (B 0x504f 50 (P 0x69655e) (P 0x816ca76e65))))))))]

theorem checkHp1_p30_9_87 : checkKAll (30) (126) 9 87 (Nat.land 0xc12006020c940821224225 (rangeMask 9 87)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (peelOutside (126) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 87)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_9_87 = true := by rfl

def hp0Cert_p30_9 : List (List CertTree) := [hp1Cert_p30_9_14,hp1Cert_p30_9_17,hp1Cert_p30_9_21,hp1Cert_p30_9_29,hp1Cert_p30_9_35,hp1Cert_p30_9_42,hp1Cert_p30_9_44,hp1Cert_p30_9_47,hp1Cert_p30_9_50,hp1Cert_p30_9_57,hp1Cert_p30_9_65,hp1Cert_p30_9_66,hp1Cert_p30_9_77,hp1Cert_p30_9_80,hp1Cert_p30_9_86,hp1Cert_p30_9_87]

theorem checkHp0_p30_9 : checkHp0Cert (30) 0xc12006020c940821224225 9 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [14,17,21,24,29,35,42,44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_9 = true := by
  unfold hp0Cert_p30_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_21 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_50 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_9_87 ?_
  rfl

end Gk04
