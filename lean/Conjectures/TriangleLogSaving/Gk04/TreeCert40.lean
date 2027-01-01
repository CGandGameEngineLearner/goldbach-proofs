import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p30_24_29 : List CertTree :=
[]

theorem checkHp1_p30_24_29 : checkKAll (30) (83) 24 29 (Nat.land 0xc12006020c940821224225 (rangeMask 24 29)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_29 = true := by rfl

def hp1Cert_p30_24_35 : List CertTree :=
[(K 0)]

theorem checkHp1_p30_24_35 : checkKAll (30) (89) 24 35 (Nat.land 0xc12006020c940821224225 (rangeMask 24 35)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_35 = true := by rfl

def hp1Cert_p30_24_42 : List CertTree :=
[(B 0x7e7c7a76 35 (K 0x7d) (K 0x7d)),(K 0x7e7876)]

theorem checkHp1_p30_24_42 : checkKAll (30) (96) 24 42 (Nat.land 0xc12006020c940821224225 (rangeMask 24 42)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_42 = true := by rfl

def hp1Cert_p30_24_44 : List CertTree :=
[(P 0x716e6c68),(K 0xa386857d7c78767069685a59),(B 0x7e7c 29 D (B 0 35 (K 0x7d) (K 0x7d)))]

theorem checkHp1_p30_24_44 : checkKAll (30) (98) 24 44 (Nat.land 0xc12006020c940821224225 (rangeMask 24 44)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_44 = true := by rfl

def hp1Cert_p30_24_47 : List CertTree :=
[(B 0x948e837f7b7a72716e686765 35 (P 0x6b6a) (K 0x6a)),(P 0x6b),(P 0x7a7672716e69686765),(P 0x958f8483807d7574716e6b68625f5e)]

theorem checkHp1_p30_24_47 : checkKAll (30) (101) 24 47 (Nat.land 0xc12006020c940821224225 (rangeMask 24 47)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_47 = true := by rfl

def hp1Cert_p30_24_50 : List CertTree :=
[(B 0x847a736e6c 35 D (B 0x85 44 D (B 0 42 (K 0x76) (K 0x76)))),(B 0x7e7a77736e 35 D (K 0)),(B 0x7c7b7a746e6c6865646261 35 D (B 0 42 (K 0x76) (K 0x76))),(P 0x8e87858483807e7d716e)]

theorem checkHp1_p30_24_50 : checkKAll (30) (104) 24 50 (Nat.land 0xc12006020c940821224225 (rangeMask 24 50)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_50 = true := by rfl

def hp1Cert_p30_24_51 : List CertTree :=
[(B 0x75 44 D (B 0 35 (B 0x78 42 (K 0x76) (K 0x76)) (B 0x78 42 (K 0x76) (K 0x76)))),(K 0),(B 0 35 (K 0x78) (K 0x78)),(B 0x75 35 (B 0x78 42 (K 0x76) (K 0x76)) (B 0x78 42 (K 0x76) (K 0x76))),(B 0x75 35 D (B 0 47 (P 0x71) (B 0 29 (B 0x72 44 D (B 0 42 (K 0x76) (K 0x76))) (B 0x72 42 (B 0x76 44 (K 0x74) (K 0x74)) (B 0x76 44 (K 0x74) (K 0x74))))))]

theorem checkHp1_p30_24_51 : checkKAll (30) (105) 24 51 (Nat.land 0xc12006020c940821224225 (rangeMask 24 51)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_51 = true := by rfl

def hp1Cert_p30_24_57 : List CertTree :=
[(B 0x866f6c67 47 (P 0x757168) (B 0x847c68 42 D (B 0 44 D (B 0 35 (B 0x7d 50 D (B 0 51 (K 0x6d) (K 0x6d))) (B 0x7d 50 (B 0x6e 51 (K 0x6d) (K 0x6d)) (B 0x6e 51 (K 0x6d) (K 0x6d))))))),(B 0x73 42 D (B 0 44 (K 0x74) (K 0x74))),(P 0x706f6e),(B 0 42 D (K 0)),(P 0x75716e6c),(B 0x6f6e6c67 35 (P 0x69) (B 0x7873 42 D (B 0 47 (P 0x71) (B 0 44 (K 0x74) (K 0x74))))),(B 0x6f 42 D (B 0 47 (P 0x71) (B 0 35 (B 0x72 50 D (B 0 44 (K 0x74) (K 0x74))) (B 0x72 44 (B 0x74 50 (K 0x6e) (K 0x6e)) (B 0x74 50 (K 0x6e) (K 0x6e))))))]

theorem checkHp1_p30_24_57 : checkKAll (30) (111) 24 57 (Nat.land 0xc12006020c940821224225 (rangeMask 24 57)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_57 = true := by rfl

def hp1Cert_p30_24_65 : List CertTree :=
[(B 0x856b6a6865 44 D (B 0 50 D (B 0 47 (B 0x84837e 42 (P 0x76) (P 0x71)) (B 0 42 (B 0x71 57 D (B 0 51 (K 0x6d) (K 0x6d))) (B 0x71 51 (B 0x6d 57 (K 0x67) (K 0x67)) (B 0x6d 57 (K 0x67) (K 0x67))))))),(B 0x6f6b5d59 44 (K 0x73) (K 0x73)),(B 0x7b 42 (P 0x85) (K 0)),(P 0x836f6b5d59),(P 0x72716b68605f5e59565453524d),(B 0x75 47 (P 0x8483) (B 0 50 D (B 0 42 (B 0x71 44 (K 0x73) (K 0x73)) (B 0x71 44 (K 0x73) (K 0x73))))),(B 0x6f6b6a68 42 D (B 0 47 (P 0x71) (B 0 50 D (B 0 44 (B 0x73 51 (K 0x6d) (K 0x6d)) (B 0x73 51 (K 0x6d) (K 0x6d))))))]

theorem checkHp1_p30_24_65 : checkKAll (30) (119) 24 65 (Nat.land 0xc12006020c940821224225 (rangeMask 24 65)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_65 = true := by rfl

def hp1Cert_p30_24_66 : List CertTree :=
[(B 0x6a686665 44 D (B 0 47 (P 0x71) (B 0 51 D (B 0 35 (B 0x69 50 D (B 0 42 (B 0x70 57 D (K 0)) (B 0x70 57 (K 0x67) (K 0x67)))) (B 0x69 42 (B 0x70 57 D (B 0 50 (K 0x6e) (K 0x6e))) (B 0x70 50 (B 0x6e 57 (K 0x67) (K 0x67)) (B 0x6e 57 (K 0x67) (K 0x67)))))))),(B 0x6a 47 (P 0x71) (B 0 50 D (B 0 51 D (B 0 42 (B 0x70 44 (K 0x72) (K 0x72)) (B 0x70 44 (K 0x72) (K 0x72)))))),(B 0 47 (P 0x71) (B 0 44 (K 0x72) (K 0x72))),(K 0),(B 0 47 (P 0x71) (B 0 42 (B 0x70 44 (K 0x72) (K 0x72)) (B 0x70 44 (K 0x72) (K 0x72)))),(B 0x6a68 42 D (B 0 47 (P 0x71) (B 0 51 D (B 0 35 (B 0x69 50 D (B 0 44 (K 0x72) (K 0x72))) (B 0x69 44 (B 0x72 50 (K 0x6e) (K 0x6e)) (B 0x72 50 (K 0x6e) (K 0x6e))))))),(B 0x6a6968666562 47 (P 0x75) (B 0 50 D (B 0 51 D (B 0 29 (B 0x63 44 D (B 0 42 (B 0x70 57 D (K 0)) (B 0x70 57 (K 0x67) (K 0x67)))) (B 0x63 42 (B 0x70 57 D (B 0 44 (K 0x72) (K 0x72))) (B 0x70 44 (B 0x72 57 (K 0x67) (K 0x67)) (B 0x72 57 (K 0x67) (K 0x67))))))))]

theorem checkHp1_p30_24_66 : checkKAll (30) (120) 24 66 (Nat.land 0xc12006020c940821224225 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_66 = true := by rfl

def t_p30_24_77_0 : CertTree := (B 0x83685d5954504f4b4a 44 (P 0x867b6c635f) (B 0 65 (B 0xa66b645b4d 50 D (B 0 42 (B 0x7671 57 D (B 0 51 (B 0x6d 66 D (K 0)) (B 0x6d 66 (K 0x5e) (K 0x5e)))) (B 0x7165 51 (B 0x6d 66 D (B 0 57 (K 0x67) (K 0x67))) (B 0x6d 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e)))))) (B 0x7c5f58 42 (B 0x766a645b53 57 D (B 0 35 (B 0x81 50 D (B 0 51 (B 0x6d 66 D (K 0)) (B 0x6d 66 (K 0x5e) (K 0x5e)))) (B 0x81 51 (B 0x72 66 D (B 0 50 (K 0x6d) (K 0x6d))) (B 0x72 50 (B 0x6d 66 (K 0x5e) (K 0x5e)) (B 0x6d 66 (K 0x5e) (K 0x5e)))))) (B 0x80716a6564 50 (B 0x73 35 D (B 0 51 (B 0x6d 66 D (B 0 57 (K 0x67) (K 0x67))) (B 0x6d 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))))) (B 0x73 51 (B 0x6d 66 D (B 0 35 (B 0x5e 57 (K 0x67) (K 0x67)) (B 0x5e 57 (K 0x67) (K 0x67)))) (B 0x6d 35 (B 0x82 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))) (B 0x82 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e)))))))))
theorem ct_p30_24_77_0 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_77_0 = true := by rfl
def t_p30_24_77_1 : CertTree := (B 0x706b6a6968635f595851504f 50 D (B 0 42 (B 0x65 57 D (B 0 44 (B 0x67 51 (K 0x6d) (K 0x6d)) (B 0x67 51 (K 0x6d) (K 0x6d)))) (B 0x65 44 (B 0x7f 51 (B 0x6d 57 (K 0x67) (K 0x67)) (B 0x6d 57 (K 0x67) (K 0x67))) (B 0x7f 51 (B 0x6d 57 (K 0x67) (K 0x67)) (B 0x6d 57 (K 0x67) (K 0x67))))))
theorem ct_p30_24_77_1 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 35 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_77_1 = true := by rfl
def t_p30_24_77_2 : CertTree := (B 0xa6837e777168645f5d59504f 57 D (B 0 35 (B 0x70 50 D (B 0 51 D (B 0 44 (K 0x67) (K 0x67)))) (B 0x70 44 (B 0x67 50 (B 0x80 51 (K 0x6d) (K 0x6d)) (B 0x80 51 (K 0x6d) (K 0x6d))) (B 0x67 50 (B 0x80 51 (K 0x6d) (K 0x6d)) (B 0x80 51 (K 0x6d) (K 0x6d))))))
theorem ct_p30_24_77_2 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_77_2 = true := by rfl
def t_p30_24_77_3 : CertTree := (B 0x7b7368 35 (B 0x72 50 D (B 0 51 D (K 0))) (B 0x72 50 (B 0x82 51 (K 0x6d) (K 0x6d)) (B 0x82 51 (K 0x6d) (K 0x6d))))
theorem ct_p30_24_77_3 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_77_3 = true := by rfl
def t_p30_24_77_4 : CertTree := (B 0x8780735c 35 D (B 0 44 (K 0x81) (K 0x81)))
theorem ct_p30_24_77_4 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 50 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_77_4 = true := by rfl
def t_p30_24_77_5 : CertTree := (B 0x8780735c 35 D (B 0 44 (K 0x81) (K 0x81)))
theorem ct_p30_24_77_5 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_77_5 = true := by rfl
def t_p30_24_77_6 : CertTree := (B 0x7b7368 35 (B 0x72 50 D (B 0 51 D (K 0))) (B 0x72 50 (B 0x81 51 (K 0x6d) (K 0x6d)) (B 0x81 51 (K 0x6d) (K 0x6d))))
theorem ct_p30_24_77_6 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_77_6 = true := by rfl
def t_p30_24_77_7 : CertTree := (B 0xb1836b68645e5953524f4d4a49 50 (P 0x7b78767473716e65) (B 0xad9887 42 (B 0x7671 57 D (B 0 44 (B 0x67 51 (K 0x6d) (K 0x6d)) (B 0x67 51 (K 0x6d) (K 0x6d)))) (B 0x7165 44 (B 0x73 51 (B 0x6d 57 (K 0x67) (K 0x67)) (B 0x6d 57 (K 0x67) (K 0x67))) (B 0x73 51 (B 0x6d 57 (K 0x67) (K 0x67)) (B 0x6d 57 (K 0x67) (K 0x67))))))
theorem ct_p30_24_77_7 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_77_7 = true := by rfl
def t_p30_24_77_8 : CertTree := (B 0x6a6968635751504f 51 D (B 0 42 (B 0x7670 57 D (B 0 50 (B 0x6d 65 D (B 0 44 (K 0x67) (K 0x67))) (B 0x6d 44 (B 0x67 65 (K 0x5f) (K 0x5f)) (B 0x67 65 (K 0x5f) (K 0x5f))))) (B 0x7065 50 (B 0x6d 65 D (B 0 44 (B 0x72 57 (K 0x67) (K 0x67)) (B 0x72 57 (K 0x67) (K 0x67)))) (B 0x6d 44 (B 0x72 57 (B 0x67 65 (K 0x5f) (K 0x5f)) (B 0x67 65 (K 0x5f) (K 0x5f))) (B 0x72 57 (B 0x67 65 (K 0x5f) (K 0x5f)) (B 0x67 65 (K 0x5f) (K 0x5f)))))))
theorem ct_p30_24_77_8 : checkOneKTree (30) (131) 24 77 0x2006020c940821000000 0x20000000000001000000 0x30420190c305860a0c908964224000 66 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_77_8 = true := by rfl
def hp1Cert_p30_24_77 : List CertTree := [t_p30_24_77_0,t_p30_24_77_1,t_p30_24_77_2,t_p30_24_77_3,t_p30_24_77_4,t_p30_24_77_5,t_p30_24_77_6,t_p30_24_77_7,t_p30_24_77_8]

theorem checkHp1_p30_24_77 : checkKAll (30) (131) 24 77 (Nat.land 0xc12006020c940821224225 (rangeMask 24 77)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_77 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 24 77)) = 0x2006020c940821000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) = 0x20000000000001000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (30))))) = 0x30420190c305860a0c908964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_24_77
  refine checkKAll_of_dirs (cs1 := [t_p30_24_77_5,t_p30_24_77_6,t_p30_24_77_7,t_p30_24_77_8]) (aBits := [29,35,42,44,47,50]) (bBits := [51,57,65,66]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_24_77_0 ?_; refine checkKDirList_cons_tree ct_p30_24_77_1 ?_; refine checkKDirList_cons_tree ct_p30_24_77_2 ?_; refine checkKDirList_cons_tree ct_p30_24_77_3 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p30_24_77_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_p30_24_77_5 ?_; refine checkKDirList_cons_tree ct_p30_24_77_6 ?_; refine checkKDirList_cons_tree ct_p30_24_77_7 ?_; refine checkKDirList_cons_tree ct_p30_24_77_8 ?_; rfl

def t_p30_24_80_0 : CertTree := (B 0x6e68655d5c5958 44 (P 0x6c6b) (B 0 65 (P 0x6c6b) (B 0 47 (B 0x84837e7c75 42 (P 0x62) (P 0x76)) (B 0 42 (B 0x7674 57 D (B 0 51 (B 0x6b 66 D (B 0 35 (K 0x5b) (K 0x5b))) (B 0x6b 35 (B 0x5b 66 (K 0x5e) (K 0x5e)) (B 0x5b 66 (K 0x5e) (K 0x5e))))) (B 0x7b62 51 (B 0x6b 66 D (B 0 35 (B 0x5b 57 (K 0x67) (K 0x67)) (B 0x5b 57 (K 0x67) (K 0x67)))) (B 0x6b 35 (B 0x5b 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))) (B 0x5b 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e)))))))))
theorem ct_p30_24_80_0 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_80_0 = true := by rfl
def t_p30_24_80_1 : CertTree := (B 0x6865635c 47 (P 0x7c75) (B 0 51 (B 0x6d6b 66 D (B 0 42 (B 0x62 57 D (B 0 44 (K 0x64) (K 0x64))) (B 0x62 44 (B 0x64 57 (K 0x67) (K 0x67)) (B 0x64 57 (K 0x67) (K 0x67))))) (B 0x6d6b 42 (B 0x62 57 D (B 0 44 (B 0x64 66 (K 0x5e) (K 0x5e)) (B 0x64 66 (K 0x5e) (K 0x5e)))) (B 0x62 44 (B 0x64 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))) (B 0x64 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e)))))))
theorem ct_p30_24_80_1 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 35 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_80_1 = true := by rfl
def t_p30_24_80_2 : CertTree := (B 0x807e706e6865605c5953504f 47 (P 0x83) (B 0 57 (P 0x67) (B 0 44 (B 0x7464 51 (K 0x6b) (K 0x6b)) (B 0x7464 51 (K 0x6b) (K 0x6b)))))
theorem ct_p30_24_80_2 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_80_2 = true := by rfl
def t_p30_24_80_3 : CertTree := (B 0x766c6a68 47 (P 0x85847e) (B 0 51 (B 0x6b 57 (K 0x67) (K 0x67)) (B 0x6b 57 (K 0x67) (K 0x67))))
theorem ct_p30_24_80_3 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_80_3 = true := by rfl
def t_p30_24_80_4 : CertTree := (P 0x7e6a68)
theorem ct_p30_24_80_4 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 47 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_80_4 = true := by rfl
def t_p30_24_80_5 : CertTree := (B 0x7d7357 47 (P 0x82) (K 0))
theorem ct_p30_24_80_5 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_80_5 = true := by rfl
def t_p30_24_80_6 : CertTree := (B 0x6a68 51 (K 0x6b) (K 0x6b))
theorem ct_p30_24_80_6 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_80_6 = true := by rfl
def t_p30_24_80_7 : CertTree := (B 0x847a716b686564625c5953504f 42 (P 0x745b4c) (P 0xb89390858174))
theorem ct_p30_24_80_7 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_80_7 = true := by rfl
def t_p30_24_80_8 : CertTree := (B 0x846a686665 47 (P 0x75) (B 0 51 D (B 0 65 D (B 0 42 (B 0x62 57 D (B 0 44 (K 0x64) (K 0x64))) (B 0x62 44 (B 0x64 57 (K 0x67) (K 0x67)) (B 0x64 57 (K 0x67) (K 0x67)))))))
theorem ct_p30_24_80_8 : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 66 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_80_8 = true := by rfl
private abbrev v_p30_24_80_9 := verifyTree (30) (134) 24 80 3 true (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) 
def t_p30_24_80_9l : CertTree := (P 0x7a74716b6564625e55)
theorem ct_p30_24_80_9l : v_p30_24_80_9 25 0x120020000000001000000 0x120060208140821000000 0x201908205060a04908920000000 0x201900000000000008920000000 [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)] t_p30_24_80_9l = true :=
  verifyTree_P (Pr1 := 0x120020000000001000000) (Pc1 := 0x120060208140021000000) (rem1 := 0x201008205040a04900920000000) (m1 := 0x201000000000000000920000000) (c1 := [(0x201000000000000000820000000,0x100000000)]) (m2 := 0) (c2 := []) rfl rfl
def t_p30_24_80_9rll : CertTree := D
theorem ct_p30_24_80_9rll : v_p30_24_80_9 23 0x120040008000001000000 0x120040208140821000000 0x908005040a04108000000000 0x908004040000008000000000 [(0x8004000000000000000000,0),(0x900000040000008000000000,0)] t_p30_24_80_9rll = true := by rfl
def t_p30_24_80_9rlr : CertTree := (B 0 29 (B 0x5855 44 D (B 0 42 (B 0x62 57 D (B 0 35 (K 0x5b) (K 0x5b))) (B 0x62 35 (B 0x5b 57 (K 0x67) (K 0x67)) (B 0x5b 57 (K 0x67) (K 0x67))))) (B 0x5855 42 (B 0x62 57 D (B 0 35 (B 0x5b 44 (K 0x64) (K 0x64)) (B 0x5b 44 (K 0x64) (K 0x64)))) (B 0x62 35 (B 0x5b 44 (B 0x64 57 (K 0x67) (K 0x67)) (B 0x64 57 (K 0x67) (K 0x67))) (B 0x5b 44 (B 0x64 57 (K 0x67) (K 0x67)) (B 0x64 57 (K 0x67) (K 0x67))))))
theorem ct_p30_24_80_9rlr : v_p30_24_80_9 23 0x120000008000001000000 0x120000208140821000000 0x908005040a04108000000000 0x908004040000008000000000 [(0x8004000000000000000000,0),(0x900000040000008000000000,0)] t_p30_24_80_9rlr = true := by rfl
def t_p30_24_80_9rl : CertTree := (B 0x8780756e6b 66 t_p30_24_80_9rll t_p30_24_80_9rlr)
theorem ct_p30_24_80_9rl : v_p30_24_80_9 24 0x120000008000001000000 0x120040208140821000000 0x201908205060a04908920000000 0x201900000000000008920000000 [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)] t_p30_24_80_9rl = true :=
  verifyTree_B (Pr1 := 0x120000008000001000000) (Pc1 := 0x120040208140821000000) (rem1 := 0x201908005060a04908920000000) (m1 := 0x201900000000000008920000000) (c1 := [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)]) (r2 := 0x908005040a04108000000000) (m2 := 0x908004040000008000000000) (c2 := [(0x8004000000000000000000,0),(0x900000040000008000000000,0)]) rfl rfl rfl ct_p30_24_80_9rll ct_p30_24_80_9rlr
def t_p30_24_80_9rrl : CertTree := (B 0x5d55 44 D (B 0 42 (B 0x62 57 D (B 0 35 (B 0x5b 66 (K 0x5e) (K 0x5e)) (B 0x5b 66 (K 0x5e) (K 0x5e)))) (B 0x62 35 (B 0x5b 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))) (B 0x5b 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))))))
theorem ct_p30_24_80_9rrl : v_p30_24_80_9 23 0x120000000000021000000 0x120040200140821000000 0x908201000a04908000000000 0x908000000000808000000000 [(0x8000000000800000000000,0),(0x900000000000008000000000,0)] t_p30_24_80_9rrl = true := by rfl
def t_p30_24_80_9rrr : CertTree := (B 0x8355 42 (B 0x62 57 D (B 0 35 (B 0x5b 44 (B 0x64 66 (K 0x5e) (K 0x5e)) (B 0x64 66 (K 0x5e) (K 0x5e))) (B 0x5b 44 (B 0x64 66 (K 0x5e) (K 0x5e)) (B 0x64 66 (K 0x5e) (K 0x5e))))) (B 0x62 35 (B 0x5b 44 (B 0x64 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))) (B 0x64 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e)))) (B 0x5b 44 (B 0x64 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))) (B 0x64 57 (B 0x67 66 (K 0x5e) (K 0x5e)) (B 0x67 66 (K 0x5e) (K 0x5e))))))
theorem ct_p30_24_80_9rrr : v_p30_24_80_9 23 0x120000000000001000000 0x120040200140801000000 0x908201000a04908000000000 0x908000000000808000000000 [(0x8000000000800000000000,0),(0x900000000000008000000000,0)] t_p30_24_80_9rrr = true := by rfl
def t_p30_24_80_9rr : CertTree := (B 0x9d87806e6b 29 t_p30_24_80_9rrl t_p30_24_80_9rrr)
theorem ct_p30_24_80_9rr : v_p30_24_80_9 24 0x120000000000001000000 0x120040200140821000000 0x201908205060a04908920000000 0x201900000000000008920000000 [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)] t_p30_24_80_9rr = true :=
  verifyTree_B (Pr1 := 0x120000000000001000000) (Pc1 := 0x120040200140821000000) (rem1 := 0x201908205060a04908920000000) (m1 := 0x201900000000000008920000000) (c1 := [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)]) (r2 := 0x908201000a04908000000000) (m2 := 0x908000000000808000000000) (c2 := [(0x8000000000800000000000,0),(0x900000000000008000000000,0)]) rfl rfl rfl ct_p30_24_80_9rrl ct_p30_24_80_9rrr
def t_p30_24_80_9r : CertTree := (B 0 51 t_p30_24_80_9rl t_p30_24_80_9rr)
theorem ct_p30_24_80_9r : v_p30_24_80_9 25 0x120000000000001000000 0x120040208140821000000 0x201908205060a04908920000000 0x201900000000000008920000000 [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)] t_p30_24_80_9r = true :=
  verifyTree_B (Pr1 := 0x120000000000001000000) (Pc1 := 0x120040208140821000000) (rem1 := 0x201908205060a04908920000000) (m1 := 0x201900000000000008920000000) (c1 := [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)]) (r2 := 0x201908205060a04908920000000) (m2 := 0x201900000000000008920000000) (c2 := [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)]) rfl rfl rfl ct_p30_24_80_9rl ct_p30_24_80_9rr
def t_p30_24_80_9 : CertTree := (B 0x685c5953504f4c 65 t_p30_24_80_9l t_p30_24_80_9r)
theorem ct_p30_24_80_9 : v_p30_24_80_9 26 0x120000000000001000000 0x120060208140821000000 0x20190c205860a0c908920000000 0x200000000000000000120000000 [(0x200000000000000000020000000,0x100000000)] t_p30_24_80_9 = true :=
  verifyTree_B (Pr1 := 0x120000000000001000000) (Pc1 := 0x120060208140821000000) (rem1 := 0x20190c205860a0c908920000000) (m1 := 0x200000000000000000120000000) (c1 := [(0x200000000000000000020000000,0x100000000)]) (r2 := 0x201908205060a04908920000000) (m2 := 0x201900000000000008920000000) (c2 := [(0x900000000000008000000000,0),(0x201000000000000000820000000,0x100000000)]) rfl rfl rfl ct_p30_24_80_9l ct_p30_24_80_9r
theorem ct_p30_24_80_9_k : checkOneKTree (30) (134) 24 80 0x12006020c940821000000 0x100000000000001000000 0x300a0190c225860a0c908964220000 77 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_80_9 = true :=
  checkOneKTree_of_verify (Pr2 := 0x120000000000001000000) (Pc2 := 0x120060208140821000000) (r2 := 0x30020190c205860a0c908964220000) (m2 := 0) (c2 := []) (r3 := 0x20190c205860a0c908920000000) (m3 := 0x200000000000000000120000000) (c3 := [(0x200000000000000000020000000,0x100000000)]) rfl rfl rfl ct_p30_24_80_9
def hp1Cert_p30_24_80 : List CertTree := [t_p30_24_80_0,t_p30_24_80_1,t_p30_24_80_2,t_p30_24_80_3,t_p30_24_80_4,t_p30_24_80_5,t_p30_24_80_6,t_p30_24_80_7,t_p30_24_80_8,t_p30_24_80_9]

theorem checkHp1_p30_24_80 : checkKAll (30) (134) 24 80 (Nat.land 0xc12006020c940821224225 (rangeMask 24 80)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_80 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 24 80)) = 0x12006020c940821000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) = 0x100000000000001000000 := by rfl
  have hRem : (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (30))))) = 0x300a0190c225860a0c908964220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_24_80
  refine checkKAll_of_dirs (cs1 := [t_p30_24_80_6,t_p30_24_80_7,t_p30_24_80_8,t_p30_24_80_9]) (aBits := [29,35,42,44,47,50,51]) (bBits := [57,65,66,77]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_24_80_0 ?_; refine checkKDirList_cons_tree ct_p30_24_80_1 ?_; refine checkKDirList_cons_tree ct_p30_24_80_2 ?_; refine checkKDirList_cons_tree ct_p30_24_80_3 ?_; refine checkKDirList_cons_tree ct_p30_24_80_4 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p30_24_80_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_p30_24_80_6 ?_; refine checkKDirList_cons_tree ct_p30_24_80_7 ?_; refine checkKDirList_cons_tree ct_p30_24_80_8 ?_; refine checkKDirList_cons_tree ct_p30_24_80_9_k ?_; rfl

def t_p30_24_86_0 : CertTree := (B 0x5d544b44 80 (P 0x3e) (B 0x50 66 (P 0x5a5251) (B 0 51 (P 0x69b4b07566) (B 0 77 (B 0x7b7256cfcab1ada4a2938483684f 65 (P 0x4d43) (P 0x6a6558)) (B 0x4641 57 (P 0x83645fc6c1866f6c636259) (B 0x6c63 44 (P 0xa08d867b6255) (B 0x6255 35 (P 0x6b6865565343) (B 0x8143 65 (P 0x56524f4d) (B 0 42 (B 0xb47e7b7a7772716e69534a 47 (B 0 50 (P 0x5b) (X 0 LeafCert.inExtraK0)) (P 0x58)) (P 0x7a72716e534a))))))))))
theorem ct_p30_24_86_0 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_86_0 = true := by rfl
def t_p30_24_86_1 : CertTree := (B 0x5a56504644 66 (P 0x57) (B 0x706963 47 (P 0x7e7d7c6b6a685f5e584f) (B 0x85685f4f 51 (P 0x66) (B 0x7d78 42 (P 0x64534a) (B 0x817472534a 44 (P 0x6d4c) (P 0x6b624c))))))
theorem ct_p30_24_86_1 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 35 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_86_1 = true := by rfl
def t_p30_24_86_2 : CertTree := (B 0x7750 47 (B 0x9a837c65c1bab88584756f68665d 44 D (P 0x7b74)) (B 0x7e68584f 57 (P 0x7b747062615f59) (B 0x7b 65 (P 0x8273716f625f5e564d) (B 0x7a5f56 50 (P 0x5b52) (B 0x8065 51 (P 0x64625e5c5b) (B 0xae7470645c53 44 (P 0x67) (B 0x81 66 D (X 0 LeafCert.inExtraK0))))))))
theorem ct_p30_24_86_2 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_86_2 = true := by rfl
def t_p30_24_86_3 : CertTree := (P 0x93807674706e6d6c675f5a)
theorem ct_p30_24_86_3 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_86_3 = true := by rfl
def t_p30_24_86_4 : CertTree := (P 0x837e7d7c7675746f6a68665f5d585650)
theorem ct_p30_24_86_4 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 47 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_86_4 = true := by rfl
def t_p30_24_86_5 : CertTree := (B 0x6968605856 51 (P 0x7570645c5b53) (B 0x7f786765645e5c5b53 44 (P 0x6662) (B 0x62 57 D (X 0 LeafCert.inExtraK0))))
theorem ct_p30_24_86_5 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 50 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_86_5 = true := by rfl
def t_p30_24_86_6 : CertTree := (P 0x6e6a68676564615f5b58)
theorem ct_p30_24_86_6 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) false t_p30_24_86_6 = true := by rfl
def t_p30_24_86_7 : CertTree := (P 0x746c68676564625f5956)
theorem ct_p30_24_86_7 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_86_7 = true := by rfl
def t_p30_24_86_8 : CertTree := (B 0x74715f 47 (P 0x6f6d6867665d58) (P 0x94856f6d6858))
theorem ct_p30_24_86_8 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_86_8 = true := by rfl
def t_p30_24_86_9 : CertTree := (P 0x69675f5a)
theorem ct_p30_24_86_9 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 66 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_86_9 = true := by rfl
def t_p30_24_86_10 : CertTree := (B 0xc18d84685046 57 (P 0x6b6259) (B 0 65 (B 0x6f56524d43 44 (P 0x90867b73) (B 0x747367 66 (P 0x6955) (P 0x6a5e55))) (B 0x7a5f56 42 (B 0x7e776f 50 (P 0x5b52) (B 0x80 51 (P 0x645c5b) (P 0x6e6d65645c))) (B 0x4a 51 (B 0xaa7564 50 (P 0x5b5352) (P 0x87805c5b)) (B 0x6453 50 (B 0xa97f78746e5e5c5b52 35 (P 0x43) (B 0 44 D (B 0 66 (P 0x4c) (X 0 LeafCert.inExtraK0)))) (P 0xa5a39a816e655c52))))))
theorem ct_p30_24_86_10 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 77 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_86_10 = true := by rfl
def t_p30_24_86_11 : CertTree := (P 0x6a68655b56)
theorem ct_p30_24_86_11 : checkOneKTree (30) (140) 24 86 0x412006020c940821000000 0x4000000000000001000000 0xa04a01908325860a0c908964200000 80 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) true t_p30_24_86_11 = true := by rfl
def hp1Cert_p30_24_86 : List CertTree := [t_p30_24_86_0,t_p30_24_86_1,t_p30_24_86_2,t_p30_24_86_3,t_p30_24_86_4,t_p30_24_86_5,t_p30_24_86_6,t_p30_24_86_7,t_p30_24_86_8,t_p30_24_86_9,t_p30_24_86_10,t_p30_24_86_11]

theorem checkHp1_p30_24_86 : checkKAll (30) (140) 24 86 (Nat.land 0xc12006020c940821224225 (rangeMask 24 86)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_24_86 = true := by
  have hPc : (Nat.land 0xc12006020c940821224225 (rangeMask 24 86)) = 0x412006020c940821000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) = 0x4000000000000001000000 := by rfl
  have hRem : (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (30))))) = 0xa04a01908325860a0c908964200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p30_24_86
  refine checkKAll_of_dirs (cs1 := [t_p30_24_86_7,t_p30_24_86_8,t_p30_24_86_9,t_p30_24_86_10,t_p30_24_86_11]) (aBits := [29,35,42,44,47,50,51]) (bBits := [57,65,66,77,80]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p30_24_86_0 ?_; refine checkKDirList_cons_tree ct_p30_24_86_1 ?_; refine checkKDirList_cons_tree ct_p30_24_86_2 ?_; refine checkKDirList_cons_tree ct_p30_24_86_3 ?_; refine checkKDirList_cons_tree ct_p30_24_86_4 ?_; refine checkKDirList_cons_tree ct_p30_24_86_5 ?_; refine checkKDirList_cons_tree ct_p30_24_86_6 ?_; rfl
  · refine checkKDirList_cons_tree ct_p30_24_86_7 ?_; refine checkKDirList_cons_tree ct_p30_24_86_8 ?_; refine checkKDirList_cons_tree ct_p30_24_86_9 ?_; refine checkKDirList_cons_tree ct_p30_24_86_10 ?_; refine checkKDirList_cons_tree ct_p30_24_86_11 ?_; rfl

def hp0Cert_p30_24 : List (List CertTree) := [hp1Cert_p30_24_29,hp1Cert_p30_24_35,hp1Cert_p30_24_42,hp1Cert_p30_24_44,hp1Cert_p30_24_47,hp1Cert_p30_24_50,hp1Cert_p30_24_51,hp1Cert_p30_24_57,hp1Cert_p30_24_65,hp1Cert_p30_24_66,hp1Cert_p30_24_77,hp1Cert_p30_24_80,hp1Cert_p30_24_86]

theorem checkHp0_p30_24 : checkHp0Cert (30) 0xc12006020c940821224225 24 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [29,35,42,44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_24 = true := by
  unfold hp0Cert_p30_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_24_86 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  rfl

def hp1Cert_p30_29_42 : List CertTree :=
[(K 0x87847d7b767372706f6d6b6a69675b)]

theorem checkHp1_p30_29_42 : checkKAll (30) (101) 29 42 (Nat.land 0xc12006020c940821224225 (rangeMask 29 42)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_42 = true := by rfl

def hp1Cert_p30_29_44 : List CertTree :=
[]

theorem checkHp1_p30_29_44 : checkKAll (30) (103) 29 44 (Nat.land 0xc12006020c940821224225 (rangeMask 29 44)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 44)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 44)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_44 = true := by rfl

def hp1Cert_p30_29_47 : List CertTree :=
[(P 0x7a76655f),(B 0x94918c8b86827e7d7b75746c685f 35 (P 0x76706d6a61) (P 0x7673706d675e5b))]

theorem checkHp1_p30_29_47 : checkKAll (30) (106) 29 47 (Nat.land 0xc12006020c940821224225 (rangeMask 29 47)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_47 = true := by rfl

def hp1Cert_p30_29_50 : List CertTree :=
[(B 0x81807d7673726e646361 42 (P 0x6f) D),(B 0x7d777673626160 35 D (K 0)),(B 0x8582817d7c7b7673726e6c6a6361 42 (P 0x60) D),(B 0x7e7d756e68665c 42 (P 0x7776726261605d51) D)]

theorem checkHp1_p30_29_50 : checkKAll (30) (109) 29 50 (Nat.land 0xc12006020c940821224225 (rangeMask 29 50)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_50 = true := by rfl

def hp1Cert_p30_29_51 : List CertTree :=
[(B 0xa9837e7d7875706e66605e5755 42 (B 0x7b7a72716d6a615d 44 D (K 0)) D),(K 0x7c71656461605e5d5b585755),(P 0x62605e),(P 0x6e696866605f),(B 0x87756e69605c57 42 (B 0x7c7b615d 35 D (B 0 44 D (B 0 47 (P 0x76) (K 0)))) D)]

theorem checkHp1_p30_29_51 : checkKAll (30) (110) 29 51 (Nat.land 0xc12006020c940821224225 (rangeMask 29 51)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_51 = true := by rfl

def hp1Cert_p30_29_57 : List CertTree :=
[(B 0x9e8d878684786c6354 42 (P 0xaf9f9c969390817e6f69) D),(P 0x6563625a),(P 0x807d755d),(B 0x7d96866f6e6c 42 D D),(B 0x9e786f6c6a675754 42 (P 0x81807e7a) D)]

theorem checkHp1_p30_29_57 : checkKAll (30) (116) 29 57 (Nat.land 0xc12006020c940821224225 (rangeMask 29 57)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 57)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_57 = true := by rfl

def hp1Cert_p30_29_65 : List CertTree :=
[(B 0x7774605d 44 D (B 0 47 (P 0x83) (B 0 50 D (B 0 51 (K 0x72) (K 0x72))))),(B 0x866f6e6d 42 D D)]

theorem checkHp1_p30_29_65 : checkKAll (30) (124) 29 65 (Nat.land 0xc12006020c940821224225 (rangeMask 29 65)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_65 = true := by rfl

def hp1Cert_p30_29_66 : List CertTree :=
[(B 0x846966 42 (B 0x817b776d6b 44 D (B 0 47 (P 0x75) (B 0 50 D (B 0 51 D (B 0 57 D (K 0)))))) D),(B 0x7a77 44 D (B 0 47 (P 0x75) (B 0 51 D (B 0 50 (K 0x73) (K 0x73))))),(B 0x86846c696663 42 (P 0x62) D),(B 0x6e6d6b6a696766 42 (B 0x70 44 D (B 0 47 (P 0x75) (B 0 50 D (B 0 51 D (B 0 57 D (K 0)))))) D)]

theorem checkHp1_p30_29_66 : checkKAll (30) (125) 29 66 (Nat.land 0xc12006020c940821224225 (rangeMask 29 66)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 66)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_66 = true := by rfl

def hp1Cert_p30_29_77 : List CertTree :=
[(B 0xaca685845f5d5854 42 (B 0x837e7a716553 44 D (B 0 50 D (B 0 57 D (B 0 51 (B 0x6e 66 D (K 0)) (B 0x6e 66 (K 0x63) (K 0x63)))))) D),(B 0x7a6bb0766fae9f857e7b7769635f5d544f4b 44 D (B 0 57 D (B 0 50 (B 0x6d 51 (K 0x6e) (K 0x6e)) (B 0x6d 51 (K 0x6e) (K 0x6e))))),(B 0x766a 42 (B 0x65 50 D (B 0x6d 44 D (B 0 57 D (B 0 51 (K 0x6e) (K 0x6e))))) D),(B 0x7e6a69 42 (B 0x65 44 D (B 0 51 D (B 0 57 D (B 0 50 (B 0x6d 65 D (K 0)) (B 0x6d 65 (K 0x64) (K 0x64)))))) D)]

theorem checkHp1_p30_29_77 : checkKAll (30) (136) 29 77 (Nat.land 0xc12006020c940821224225 (rangeMask 29 77)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 77)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_77 = true := by rfl

def hp1Cert_p30_29_80 : List CertTree :=
[(B 0xa6a385735f5e5d5c 42 (B 0x62 44 D (B 0 47 (P 0x67) (B 0 57 D (B 0 51 (B 0x6b 66 D (K 0)) (B 0x6b 66 (K 0x63) (K 0x63)))))) D),(B 0x77746d6a65 44 D (B 0 47 (P 0x67) (B 0 57 D (B 0 65 D (B 0 51 (B 0x6b 66 D (K 0)) (B 0x6b 66 (K 0x63) (K 0x63))))))),(B 0x765f5d5c 42 (B 0x806562 44 D (B 0x6d 57 D (B 0 65 D (B 0 51 (B 0x746e 66 D (B 0 35 (K 0x5b) (K 0x5b))) (B 0x6e6b 35 (B 0x5b 66 (K 0x63) (K 0x63)) (B 0x5b 66 (K 0x63) (K 0x63))))))) D)]

theorem checkHp1_p30_29_80 : checkKAll (30) (139) 29 80 (Nat.land 0xc12006020c940821224225 (rangeMask 29 80)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 80)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_80 = true := by rfl

def hp1Cert_p30_29_86 : List CertTree :=
[(B 0x5d56544b49 47 (P 0x9a9384756b6a65645c5b58554f46) (B 0xab7b6c63584f 42 (P 0xa7a09181774a) D)),(B 0x7b77655d56544b 51 (P 0x605c53) (B 0xbb635c53 57 (P 0x5a59) (P 0x8381807259))),(B 0x5d56544f4b 42 (B 0x7b774a 51 (P 0x5c53) (B 0x656353 57 (P 0x5a59) (P 0x838180727159))) D),(B 0x5d5c54504b49 42 (P 0x4a) D)]

theorem checkHp1_p30_29_86 : checkKAll (30) (145) 29 86 (Nat.land 0xc12006020c940821224225 (rangeMask 29 86)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 86)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_86 = true := by rfl

def hp1Cert_p30_29_87 : List CertTree :=
[(B 0x786f6c69635e4c4b49 42 (P 0x7b7271) D),(P 0x847d766e6c64625f),(P 0x6c625f5c),(B 0x6f6c655c595856 42 (P 0x7161) D)]

theorem checkHp1_p30_29_87 : checkKAll (30) (146) 29 87 (Nat.land 0xc12006020c940821224225 (rangeMask 29 87)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 87)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 87)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_29_87 = true := by rfl

def hp0Cert_p30_29 : List (List CertTree) := [hp1Cert_p30_29_42,hp1Cert_p30_29_44,hp1Cert_p30_29_47,hp1Cert_p30_29_50,hp1Cert_p30_29_51,hp1Cert_p30_29_57,hp1Cert_p30_29_65,hp1Cert_p30_29_66,hp1Cert_p30_29_77,hp1Cert_p30_29_80,hp1Cert_p30_29_86,hp1Cert_p30_29_87]

theorem checkHp0_p30_29 : checkHp0Cert (30) 0xc12006020c940821224225 29 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [35,42,44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_29 = true := by
  unfold hp0Cert_p30_29
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_29_87 ?_
  rfl

def hp0Cert_p30_35 : List (List CertTree) :=
[[],[(K 0x835652)],[(P 0x6b6a53),(P 0xafaca6a083807f7d7c78767574726d6866635f5e5552)],[(P 0x7b),(P 0xafa39e9c9a858281807d7c7b7a78736e6764635e5c5b5855),(B 0xaf9e9d918e8584817e7d7876756e68665c51 42 (P 0x6b53) D)],[(K 0x866c6b),(P 0x80),(P 0x83819c90847d78756e6665)],[(P 0x53),(B 0x837b6352 42 (P 0x6b696160) D),(P 0xaba99f9d9a938e878584807f7e7c787472706968665d5a55),(B 0x787557 42 (P 0xafaca9a6a5a2a09f9693908d8b87867b77726f6c5e5653) D)],[(B 0x87847e776657534f 47 (P 0x75715f58) (B 0x9c9a938d8570695851 51 (P 0x7a6b) (B 0x716b63 50 D (B 0 57 D (B 0 44 (K 0x72) (K 0x72))))))],[(B 0x85847765635f5a58 50 (P 0x5b) (B 0x7a766a 57 D (B 0 51 (B 0x6e 66 D (B 0 44 (K 0x67) (K 0x67))) (B 0x6e 44 (B 0x67 66 (K 0x69) (K 0x69)) (B 0x67 66 (K 0x69) (K 0x69))))))],[(B 0x777363 47 (P 0x7067) (B 0 57 (P 0x78) (B 0 51 (B 0x7d7874 66 D (B 0 44 (K 0x64) (K 0x64))) (B 0x78746b 44 (B 0x64 66 (K 0x69) (K 0x69)) (B 0x64 66 (K 0x69) (K 0x69)))))),(B 0x845f5e55504947 42 (B 0x7363624c4a 57 D (B 0x82 66 (B 0x7069 51 D (B 0 44 (K 0x64) (K 0x64))) (B 0x7069 44 (B 0x64 51 (K 0x6b) (K 0x6b)) (B 0x64 51 (K 0x6b) (K 0x6b))))) D)],[(B 0x775a5651 57 (P 0x7471706c69626059) (P 0x7f7a71706fad7b59)),(B 0x6d5c5a59 42 (B 0x776256 44 D (P 0x7b64)) D)],[(B 0x716f6c5e 66 (P 0x66) (P 0x7e7a)),(P 0x817b6f6d69635e),(P 0x7b7473726e6c6965645e5d),(P 0x746d6c6b)]]

theorem checkHp0_p30_35 : checkHp0Cert (30) 0xc12006020c940821224225 35 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [42,44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_35 = true := by rfl

def hp1Cert_p30_42_44 : List CertTree :=
[]

theorem checkHp1_p30_42_44 : checkKAll (30) (116) 42 44 (Nat.land 0xc12006020c940821224225 (rangeMask 42 44)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 44)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_44 = true := by rfl

def hp1Cert_p30_42_47 : List CertTree :=
[]

theorem checkHp1_p30_42_47 : checkKAll (30) (119) 42 47 (Nat.land 0xc12006020c940821224225 (rangeMask 42 47)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_47 = true := by rfl

def hp1Cert_p30_42_50 : List CertTree :=
[(B 0x6f6e6c6b 47 (P 0x83) (K 0)),(P 0x8483827f6665)]

theorem checkHp1_p30_42_50 : checkKAll (30) (122) 42 50 (Nat.land 0xc12006020c940821224225 (rangeMask 42 50)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_50 = true := by rfl

def hp1Cert_p30_42_51 : List CertTree :=
[(B 0 47 (P 0x83) (K 0)),(B 0 47 (P 0x83) (B 0 44 (K 0x81) (K 0x81)))]

theorem checkHp1_p30_42_51 : checkKAll (30) (123) 42 51 (Nat.land 0xc12006020c940821224225 (rangeMask 42 51)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (peelOutside (123) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_51 = true := by rfl

def hp1Cert_p30_42_65 : List CertTree :=
[(B 0x7c74a1867e6c615a 47 (P 0x76) (B 0 50 D (B 0 57 D (B 0 51 (K 0x7a) (K 0x7a))))),(P 0xa7a6a49f9e9a989594938f86858477756f6b685853),(P 0x86827f7c775c58),(B 0x83958581787775716b6a696664615f5b58 50 D (K 0)),(P 0x7b775c58)]

theorem checkHp1_p30_42_65 : checkKAll (30) (137) 42 65 (Nat.land 0xc12006020c940821224225 (rangeMask 42 65)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 65)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_65 = true := by rfl

def hp1Cert_p30_42_66 : List CertTree :=
[(B 0x7a74 47 (P 0x75) (B 0 51 D (B 0 57 D (B 0 50 (K 0x78) (K 0x78))))),(P 0x5f58575653),(B 0x7e7a7877745c5a585756 51 D (B 0 57 D (K 0))),(P 0x5b5a585756),(P 0x5b5a585756),(B 0x87847e77665753 51 (P 0xaba7a4a3a2a09e9a958d8b86817f7c78) (B 0x816956 47 (P 0xb29f857c756f6b685f51) (B 0xaba58d857c716f6e5f51 50 D (B 0 57 D (B 0 44 (K 0x72) (K 0x72))))))]

theorem checkHp1_p30_42_66 : checkKAll (30) (138) 42 66 (Nat.land 0xc12006020c940821224225 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (138) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_66 = true := by rfl

def hp1Cert_p30_42_77 : List CertTree :=
[(B 0x86856c635a4f4e4d 57 (P 0x59) (B 0xa56f 51 (B 0x836e 66 D (B 0 50 (B 0x6d 65 D (K 0)) (B 0x6d 65 (K 0x71) (K 0x71)))) (B 0x7a6e 50 (B 0x6d 65 D (B 0 66 (K 0x70) (K 0x70))) (B 0x6d 65 (B 0x71 66 (K 0x70) (K 0x70)) (B 0x71 66 (K 0x70) (K 0x70)))))),(B 0x9e86858077656160 57 (P 0x62) (B 0x7673 65 D (B 0 51 (B 0x6e 66 D (K 0)) (B 0x6e 66 (K 0x70) (K 0x70))))),(B 0xaa9d9586858477756b655c 57 (P 0x747159) (B 0x767472 66 D (B 0 65 (K 0x71) (K 0x71)))),(P 0x7c7b77767371706e6d6c6b65605f5e),(B 0x817f7771706e6b6a656463615f5e 57 D (K 0)),(B 0x78777370696563 57 D (B 0 65 (K 0x71) (K 0x71)))]

theorem checkHp1_p30_42_77 : checkKAll (30) (149) 42 77 (Nat.land 0xc12006020c940821224225 (rangeMask 42 77)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 77)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_77 = true := by rfl

def hp1Cert_p30_42_80 : List CertTree :=
[(B 0xa3806c 57 D (B 0x74 65 D (B 0x7c 47 (P 0x6765) (B 0 51 (B 0x6b 66 D (B 0 77 (K 0x65) (K 0x65))) (B 0x6b 66 (B 0x70 77 (K 0x65) (K 0x65)) (B 0x70 77 (K 0x65) (K 0x65))))))),(P 0x847573),(B 0x95918f87868380777675746562615f5856 57 D (B 0 65 D (B 0 66 D (K 0)))),(P 0x6362615f5c),(P 0x6362615f5c),(B 0x7e787473 57 D (B 0 65 D (K 0))),(B 0x76736d6a5e5c 57 D (B 0 65 D (B 0x82 51 (B 0x6b 66 D (K 0)) (B 0x6b 66 (K 0x70) (K 0x70)))))]

theorem checkHp1_p30_42_80 : checkKAll (30) (152) 42 80 (Nat.land 0xc12006020c940821224225 (rangeMask 42 80)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 80)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_80 = true := by rfl

def hp1Cert_p30_42_86 : List CertTree :=
[(P 0x5a594e),(P 0x95868477756f665d5856),(B 0xa09e8680787769645856 66 (P 0x665e) (P 0x7e7d655e)),(B 0x9d867765645c585655 57 D (P 0x6d59)),(P 0x9d9a9682807b777164),(P 0x7271706e656462),(B 0xa09d868584837765645c585655 57 (P 0x6759) (P 0x6d59)),(B 0x9a80776462615e 57 D (P 0x8274))]

theorem checkHp1_p30_42_86 : checkKAll (30) (158) 42 86 (Nat.land 0xc12006020c940821224225 (rangeMask 42 86)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (peelOutside (158) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_86 = true := by rfl

def hp1Cert_p30_42_87 : List CertTree :=
[(P 0x807f7875716c6966656362),(P 0x6a69656463),(P 0x7b73716c6b69656463)]

theorem checkHp1_p30_42_87 : checkKAll (30) (159) 42 87 (Nat.land 0xc12006020c940821224225 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (159) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_42_87 = true := by rfl

def hp0Cert_p30_42 : List (List CertTree) := [hp1Cert_p30_42_44,hp1Cert_p30_42_47,hp1Cert_p30_42_50,hp1Cert_p30_42_51,hp1Cert_p30_42_65,hp1Cert_p30_42_66,hp1Cert_p30_42_77,hp1Cert_p30_42_80,hp1Cert_p30_42_86,hp1Cert_p30_42_87]

theorem checkHp0_p30_42 : checkHp0Cert (30) 0xc12006020c940821224225 42 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_42 = true := by
  unfold hp0Cert_p30_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_51 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_42_87 ?_
  rfl

def hp0Cert_p30_44 : List (List CertTree) :=
[]

theorem checkHp0_p30_44 : checkHp0Cert (30) 0xc12006020c940821224225 44 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_44 = true := by rfl

def hp0Cert_p30_47 : List (List CertTree) :=
[]

theorem checkHp0_p30_47 : checkHp0Cert (30) 0xc12006020c940821224225 47 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [50,51,57,65,66,77,80,86,87] hp0Cert_p30_47 = true := by rfl

def hp0Cert_p30_50 : List (List CertTree) :=
[]

theorem checkHp0_p30_50 : checkHp0Cert (30) 0xc12006020c940821224225 50 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [51,57,65,66,77,80,86,87] hp0Cert_p30_50 = true := by rfl

def hp0Cert_p30_51 : List (List CertTree) :=
[]

theorem checkHp0_p30_51 : checkHp0Cert (30) 0xc12006020c940821224225 51 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [57,65,66,77,80,86,87] hp0Cert_p30_51 = true := by rfl

def hp0Cert_p30_57 : List (List CertTree) :=
[]

theorem checkHp0_p30_57 : checkHp0Cert (30) 0xc12006020c940821224225 57 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [65,66,77,80,86,87] hp0Cert_p30_57 = true := by rfl

def hp0Cert_p30_65 : List (List CertTree) :=
[]

theorem checkHp0_p30_65 : checkHp0Cert (30) 0xc12006020c940821224225 65 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [66,77,80,86,87] hp0Cert_p30_65 = true := by rfl

def hp0Cert_p30_66 : List (List CertTree) :=
[]

theorem checkHp0_p30_66 : checkHp0Cert (30) 0xc12006020c940821224225 66 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [77,80,86,87] hp0Cert_p30_66 = true := by rfl

def hp0Cert_p30_77 : List (List CertTree) :=
[]

theorem checkHp0_p30_77 : checkHp0Cert (30) 0xc12006020c940821224225 77 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [80,86,87] hp0Cert_p30_77 = true := by rfl

def hp0Cert_p30_80 : List (List CertTree) :=
[]

theorem checkHp0_p30_80 : checkHp0Cert (30) 0xc12006020c940821224225 80 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [86,87] hp0Cert_p30_80 = true := by rfl

def hp0Cert_p30_86 : List (List CertTree) :=
[]

theorem checkHp0_p30_86 : checkHp0Cert (30) 0xc12006020c940821224225 86 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [87] hp0Cert_p30_86 = true := by rfl

def hp0Cert_p30_87 : List (List CertTree) :=
[]

theorem checkHp0_p30_87 : checkHp0Cert (30) 0xc12006020c940821224225 87 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [] hp0Cert_p30_87 = true := by rfl

def hp0Cert_p32_0 : List (List CertTree) :=
[[],[(P 0x7f7c78767572706d6c67)],[(P 0x7b726f6d6c6967666463),(P 0x85827c7876706d6a696764635e5d5a5857)],[(P 0x857f7c7876756f6d6a67615e5d58),(P 0x7f7e7c78756f6d6a6766615e5d58),(P 0x88827c726d6c6a696764615e5d58)],[(P 0xb2857f7c76706d67666463615e5b5852),(P 0x6d6c6a69676663605e5d5b5a58),(P 0x7c766d6a69666463605e5b),(B 0x706d6a5e5b58524f4e4c4b49 15 (P 0x948e857f7c7667666151) (P 0xbeae9693858478756651))],[(B 0x635e4f4c494342 42 (B 0x7cc1a57b72 54 (P 0x8176736c5b4e) (P 0x76696761c0baac82)) (B 0x81 60 (B 0xcac1c06d69605b5a 39 (P 0x847f706f58) (P 0x6c676157)) (B 0x5248 39 (P 0xa39d847f786d6c6961) (B 0x6c 54 (P 0x7e7875706f604e) (P 0x85847f766f6d60))))),(P 0x5d5b58),(P 0x706a605e),(B 0x635e5b5452514f4c49 42 (P 0x726c6964605a) (B 0x786c6964605a 54 (P 0x4e) (B 0x7f7058 39 D (K 0x57))))],[(B 0x7c6d675e5b55524f4c494843403d3c3a3937 39 (P 0x635857) (P 0x88786357)),(P 0x605e5b58),(P 0x6d6a5d5b5a5857555452),(P 0x9c877f6d6766645e5b5855524f4c4948),(P 0x7c6967645e5b5855524f4c49484340),(P 0x6f6d635e5d57555452514f4e362a)]]

theorem checkHp0_p32_0 : checkHp0Cert (32) 0x9000001040048000008001 0 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [15,39,42,54,60,84,87] hp0Cert_p32_0 = true := by rfl

def hp0Cert_p32_15 : List (List CertTree) :=
[[],[(P 0x8584827b7675706d6c6967666463605d5b5a5857)],[(K 0xa39d87847c7876706d69676663615e5d5b58),(B 0xa6848281766d6a676664615d5b58 39 (P 0x877c7b787257) (P 0x877e7c7b636057))],[(K 0x8478757372706f6d6c6a6967665e),(P 0x88857572b8b5b2a59c9a82817e7c7b666463615b5852),(B 0x9d947f6f696766646361605e545251 39 D (P 0x8270))],[(B 0x76b2ab9d847f73706d6a5e5b 42 D (P 0x6c69)),(P 0xab9c9a877c6c6a615e5d5b5a),(B 0x705e5b 42 (P 0x63615a5855) (P 0x9c877b78736d6c69))],[(P 0x8773706a64635e5d5b58),(P 0x9688817b736c6463615d5b58575552),(P 0x75706a6663615e5d5b585755),(P 0x7f7673696463615e5d5b58575552),(B 0x6d695e585554524e4c494845 54 (P 0x88857c706a665b) (B 0x6a66 42 (P 0x817667635b) (P 0xa09d827e63)))]]

theorem checkHp0_p32_15 : checkHp0Cert (32) 0x9000001040048000008001 15 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [39,42,54,60,84,87] hp0Cert_p32_15 = true := by rfl

def hp0Cert_p32_39 : List (List CertTree) :=
[[],[(P 0x7b787675736c69676664)],[(B 0x70ae7b6d6a5b575552 54 (P 0xa9a69a94938d88877c737266635d51) (P 0xa6a3a09f9488878584827f787675635d5a)),(X 0x9c8d87847c757370636160 (LeafCert.neither [59,44] [(51,[(-1,-1)])] [59,44] [[(51,1),(59,1),(66,1),(72,1),(74,1),(80,1)],[(44,1),(51,-1),(65,1),(72,-1),(74,-1),(80,-1),(81,1),(87,1)]] 0x105040808000000000000 1 [(-1,-4)]))],[(P 0x7f7672706d6967)],[(B 0x8178726f6d676361605d5b 54 D (P 0x8276)),(B 0x786f6c 42 (P 0x67) (P 0x767372)),(P 0x78706f6c),(P 0x5e5d5b)]]

theorem checkHp0_p32_39 : checkHp0Cert (32) 0x9000001040048000008001 39 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [42,54,60,84,87] hp0Cert_p32_39 = true := by rfl

def hp0Cert_p32_42 : List (List CertTree) :=
[[],[(X 0xa08884827f7c7b787673706f6c6a696463 LeafCert.inExtraK0)],[(P 0x84827e7c787573726d6c676663605a),(K 0x847f7e73726d6c6a6766646360)],[(P 0x767270666463615d5b),(P 0x73726f6d),(P 0x82817e7875726f6d6966635e5d5b5a575554)]]

theorem checkHp0_p32_42 : checkHp0Cert (32) 0x9000001040048000008001 42 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [54,60,84,87] hp0Cert_p32_42 = true := by rfl

def hp0Cert_p32_54 : List (List CertTree) :=
[[],[(P 0x7f7e7c78767572706f6d6c6766646160)],[(P 0x7f757372706f6c67666463),(P 0x7f7673)]]

theorem checkHp0_p32_54 : checkHp0Cert (32) 0x9000001040048000008001 54 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [60,84,87] hp0Cert_p32_54 = true := by rfl

def hp0Cert_p32_60 : List (List CertTree) :=
[[],[(P 0x827876757372)]]

theorem checkHp0_p32_60 : checkHp0Cert (32) 0x9000001040048000008001 60 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [84,87] hp0Cert_p32_60 = true := by rfl

def hp0Cert_p32_84 : List (List CertTree) :=
[[]]

theorem checkHp0_p32_84 : checkHp0Cert (32) 0x9000001040048000008001 84 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [87] hp0Cert_p32_84 = true := by rfl

def hp0Cert_p32_87 : List (List CertTree) :=
[]

theorem checkHp0_p32_87 : checkHp0Cert (32) 0x9000001040048000008001 87 (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) [] hp0Cert_p32_87 = true := by rfl

def treeCert_p32 : List (List (List CertTree)) := [hp0Cert_p32_0,hp0Cert_p32_15,hp0Cert_p32_39,hp0Cert_p32_42,hp0Cert_p32_54,hp0Cert_p32_60,hp0Cert_p32_84,hp0Cert_p32_87]

theorem checkTree_p32 : checkForSCert (32) (inExtraK0 (32)) (inExtra (32)) (inLoss (32)) treeCert_p32 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(32 : Int))) = 0x9000001040048000008001 := by rfl
  have hA : (Nat.land 0x9000001040048000008001 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x9000001040048000008001 = [0,15,39,42,54,60,84,87] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p32
  refine checkForSCertLoop_cons checkHp0_p32_0 ?_
  refine checkForSCertLoop_cons checkHp0_p32_15 ?_
  refine checkForSCertLoop_cons checkHp0_p32_39 ?_
  refine checkForSCertLoop_cons checkHp0_p32_42 ?_
  refine checkForSCertLoop_cons checkHp0_p32_54 ?_
  refine checkForSCertLoop_cons checkHp0_p32_60 ?_
  refine checkForSCertLoop_cons checkHp0_p32_84 ?_
  refine checkForSCertLoop_cons checkHp0_p32_87 ?_
  rfl

def hp1Cert_p33_2_24 : List CertTree :=
[(P 0x73),(P 0x867e7c7b767572),(P 0x837d7b75)]

theorem checkHp1_p33_2_24 : checkKAll (33) (59) 2 24 (Nat.land 0x5025000840908105224804 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_24 = true := by rfl

def hp1Cert_p33_2_26 : List CertTree :=
[]

theorem checkHp1_p33_2_26 : checkKAll (33) (61) 2 26 (Nat.land 0x5025000840908105224804 (rangeMask 2 26)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_26 = true := by rfl

def hp1Cert_p33_2_32 : List CertTree :=
[(P 0x8277)]

theorem checkHp1_p33_2_32 : checkKAll (33) (67) 2 32 (Nat.land 0x5025000840908105224804 (rangeMask 2 32)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (peelOutside (67) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_32 = true := by rfl

def hp1Cert_p33_2_39 : List CertTree :=
[(B 0x876d 17 D (P 0x82)),(B 0x89 24 D D),(P 0x7b),(P 0x84776d)]

theorem checkHp1_p33_2_39 : checkKAll (33) (74) 2 39 (Nat.land 0x5025000840908105224804 (rangeMask 2 39)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_39 = true := by rfl

def hp1Cert_p33_2_44 : List CertTree :=
[(B 0x8380766b676362 17 D (P 0x887f746d61)),(B 0x9e786b6362 14 (P 0x7067) (P 0x7c767067)),(P 0x68),(P 0x73),(B 0x9487766b676362 17 D (P 0x8883746d61))]

theorem checkHp1_p33_2_44 : checkKAll (33) (79) 2 44 (Nat.land 0x5025000840908105224804 (rangeMask 2 44)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_44 = true := by rfl

def hp1Cert_p33_2_47 : List CertTree :=
[(B 0x6863615f5b5a 24 (P 0x727169676665) D),(P 0x737170696766),(P 0x6f6e69),(P 0x72),(P 0x736d),(P 0x827c777170696766),(B 0x7c69686766 11 (P 0x8364) (P 0x837e64)),(B 0xb874696663615f5e5a 24 (P 0x716b) D)]

theorem checkHp1_p33_2_47 : checkKAll (33) (82) 2 47 (Nat.land 0x5025000840908105224804 (rangeMask 2 47)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_47 = true := by rfl

def hp1Cert_p33_2_54 : List CertTree :=
[(B 0xa687756961 24 (P 0x7b) D),(B 0x756d6961 26 (P 0x706c) (P 0x7f70)),(P 0x726f6d),(P 0x8674),(B 0x9783756f69686160 24 (B 0x7b71 11 (P 0x5d) (B 0 17 D (B 0 39 D (P 0x63)))) D)]

theorem checkHp1_p33_2_54 : checkKAll (33) (89) 2 54 (Nat.land 0x5025000840908105224804 (rangeMask 2 54)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_54 = true := by rfl

def hp1Cert_p33_2_59 : List CertTree :=
[(B 0x777069665c5a 24 (P 0x7b6b65) D),(B 0x77706967665c 24 (P 0x948665) D),(P 0x7f7c70696665635e5c),(P 0x72706966),(P 0x74706966),(P 0x7f7c70696665635e5c),(P 0x7f7c9d77706967665c),(B 0x777570695c5a55 14 (P 0x8360) (P 0x86846f60))]

theorem checkHp1_p33_2_59 : checkKAll (33) (94) 2 59 (Nat.land 0x5025000840908105224804 (rangeMask 2 59)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_59 = true := by rfl

def hp1Cert_p33_2_72 : List CertTree :=
[(B 0x87786c696663605a5451 14 (P 0x7b75726f52) (P 0x7e75615b52)),(P 0x7b7875726f6c6966635d5b5a57),(B 0x5b514c 24 (B 0xb59e7b6c5c52 21 (P 0x65605d4f4e) (P 0x684f)) D),(P 0x6f65636261605e5d5b51),(P 0x6c6a686561605d5c5b),(P 0xa7a1a0897a756f605d5b514f),(P 0x6563605c5b)]

theorem checkHp1_p33_2_72 : checkKAll (33) (107) 2 72 (Nat.land 0x5025000840908105224804 (rangeMask 2 72)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_72 = true := by rfl

def hp1Cert_p33_2_74 : List CertTree :=
[(B 0x69665a4d4b 24 (P 0x7b776b5c56) D),(B 0x696866615a554d 26 (P 0x7067646058) (B 0x58 32 (B 0x7c766d 59 D (P 0x5b)) (P 0x7faca37776))),(B 0x706966615e5a56544f4d 24 (P 0x6553) D),(P 0x6963),(P 0x75696662615a),(B 0x756f686261605a55 44 (B 0x74 47 (P 0x6d5b) (B 0x5b 17 D (B 0x6d 26 D (B 0 32 (B 0 39 D (B 0 24 (K 0) D)) (P 0x5e))))) (P 0x9c847e)),(B 0x70696866615e5a5655544f4d 24 (P 0x6553) D),(P 0x6865)]

theorem checkHp1_p33_2_74 : checkKAll (33) (109) 2 74 (Nat.land 0x5025000840908105224804 (rangeMask 2 74)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_74 = true := by rfl

def hp1Cert_p33_2_77 : List CertTree :=
[(B 0x5a4b4a45413c 24 (P 0x7b6b69665c5347) D),(B 0x5a524b4a464541 24 (B 0xbb746d6b6966615c5347 26 (P 0x625e55) (P 0x94867c)) D),(B 0x787570615a5554524c4b4a464541 24 (P 0x625c47) D),(P 0x696361),(P 0x75746d6b66615f5e5c5a58),(P 0x7f706d6966655e5b5a),(B 0x62605f53514c 11 (P 0x4f) (P 0x876e675b)),(B 0x4a4541 24 (B 0x6966615ac87b776b5c56 39 D (B 0x62 11 (P 0x46) (B 0 17 D (B 0 59 D (B 0x4f 26 (P 0x55) (B 0x70 72 (P 0x42) (B 0x8358 47 (P 0x6d49) (P 0x85)))))))) D)]

theorem checkHp1_p33_2_77 : checkKAll (33) (112) 2 77 (Nat.land 0x5025000840908105224804 (rangeMask 2 77)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_77 = true := by rfl

def hp1Cert_p33_2_84 : List CertTree :=
[(B 0x4340 14 (P 0x61605e5a57) (B 0x6657 72 (P 0x63605e5a58) (B 0xce5d4e3f 24 (P 0x5e5a5849) (B 0x52 39 (P 0x867a6f6b61) (B 0x7e6f61 21 (P 0xcdbe5f5950) (B 0x46 47 (P 0xa09b87827d6a) (B 0x58 32 D (B 0 54 (P 0x51) (B 0 26 (B 0xb0817f756c67 17 (B 0x544b 74 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)) (P 0x42)) (B 0x69676354 17 (P 0x5a4b42) (B 0x554b42 59 (B 0x4c 74 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)) (B 0x4c 74 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0))))))))))))),(P 0x7069676661605a575552),(B 0x5a554f4543 21 (P 0x8076696766615f5946) (B 0x5246 59 (P 0x77746c6966655e4b) (B 0x5e4c 24 (P 0xb883716966626149) (B 0x61 14 (P 0x66) (B 0x66 44 (P 0xa47e7875745b) (B 0x755b 26 (P 0x6c635d4b) (P 0x7f7c706d694b))))))),(P 0x696766615f5a5955544f),(P 0x666261),(B 0x9286736c665e5a5554524f4c 14 D (P 0x9d8857)),(P 0x6766615e5a57555452),(P 0x61605e5a),(P 0x5d),(P 0x61605e5a),(P 0x6766615e5a57555452),(P 0x77746c6966655e5a575554524f),(P 0x7069676661605a575552),(B 0x564f454340 21 (P 0x696866615a5857555046) (B 0x6846 24 (P 0x71706665615a58575553) (P 0x86706661bebcb9b17b7765))),(B 0x69665a5753524140 24 (B 0xb26b62 39 (B 0x81 14 D (B 0x51 17 (P 0x7c) (P 0x54))) (P 0x71)) (P 0x756562))]

theorem checkHp1_p33_2_84 : checkKAll (33) (119) 2 84 (Nat.land 0x5025000840908105224804 (rangeMask 2 84)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 84)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 84)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_84 = true := by rfl

def hp1Cert_p33_2_86 : List CertTree :=
[(B 0x59524a45413c3a3833 24 (P 0x716b3e) D),(B 0x594a45413c3a38 24 (P 0x716b69615a5654523e) D),(B 0x7569635a5954524b4543 24 (P 0xaeaba77b5647) D),(B 0x7462c4b475726e69635a5452504b4543 24 (P 0x44) D),(P 0x69685a59),(B 0x7a5943403f 24 (P 0x53524f4e44) D),(B 0x594a45413c3a38 24 (P 0x706b69615a5654523e) D),(B 0x59524a45413c3a3833 24 (P 0x716b3e) D),(B 0x5c594a43413834 24 (P 0x68665a57565547) (B 0x6b52 14 D (B 0x57 72 D (B 0x3f 11 (P 0x4e453c) (B 0x666154453c 26 (P 0x63554b) (P 0x87827370695a554b))))))]

theorem checkHp1_p33_2_86 : checkKAll (33) (121) 2 86 (Nat.land 0x5025000840908105224804 (rangeMask 2 86)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_2_86 = true := by rfl

def hp0Cert_p33_2 : List (List CertTree) := [hp1Cert_p33_2_24,hp1Cert_p33_2_26,hp1Cert_p33_2_32,hp1Cert_p33_2_39,hp1Cert_p33_2_44,hp1Cert_p33_2_47,hp1Cert_p33_2_54,hp1Cert_p33_2_59,hp1Cert_p33_2_72,hp1Cert_p33_2_74,hp1Cert_p33_2_77,hp1Cert_p33_2_84,hp1Cert_p33_2_86]

theorem checkHp0_p33_2 : checkHp0Cert (33) 0x5025000840908105224804 2 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [11,14,17,21,24,26,32,39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_2 = true := by
  unfold hp0Cert_p33_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_2_86 ?_
  rfl

def hp1Cert_p33_11_24 : List CertTree :=
[(B 0x8382817f7e7b77767573726f 17 (P 0x84) (P 0x85)),(B 0x827d7b76757473726f 17 (X 0 LeafCert.inExtraK0) (P 0x84))]

theorem checkHp1_p33_11_24 : checkKAll (33) (68) 11 24 (Nat.land 0x5025000840908105224804 (rangeMask 11 24)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_24 = true := by rfl

def hp1Cert_p33_11_26 : List CertTree :=
[]

theorem checkHp1_p33_11_26 : checkKAll (33) (70) 11 26 (Nat.land 0x5025000840908105224804 (rangeMask 11 26)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (peelOutside (70) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_26 = true := by rfl

def hp1Cert_p33_11_32 : List CertTree :=
[(B 0x89766f6e6c 24 (P 0xaba07f7e7b776b63) D),(P 0x82),(B 0xab8784837f7e7b7776736f6e6b67 17 D (B 0 21 (P 0x74) (X 0 LeafCert.inExtraK0))),(P 0x85)]

theorem checkHp1_p33_11_32 : checkKAll (33) (76) 11 32 (Nat.land 0x5025000840908105224804 (rangeMask 11 32)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_32 = true := by rfl

def hp1Cert_p33_11_39 : List CertTree :=
[(B 0x9c8d89837a6c6758 24 (B 0x80736f 17 (P 0x888578) (P 0x888575)) D),(B 0x7875 24 (P 0x8583) D),(P 0x7e7c666460),(P 0x85817f7c767573),(B 0x849e8878736f6c696760 24 D D)]

theorem checkHp1_p33_11_39 : checkKAll (33) (83) 11 39 (Nat.land 0x5025000840908105224804 (rangeMask 11 39)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 39)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 39)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_39 = true := by rfl

def hp1Cert_p33_11_47 : List CertTree :=
[(B 0x8378635f 24 (P 0x7b71706f6d65) D),(B 0x857c7b72716f6d 26 (P 0x81) (P 0x7d)),(B 0xa08e86836f6c6764 32 (P 0x7877) (P 0x77))]

theorem checkHp1_p33_11_47 : checkKAll (33) (91) 11 47 (Nat.land 0x5025000840908105224804 (rangeMask 11 47)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_47 = true := by rfl

def hp1Cert_p33_11_54 : List CertTree :=
[(B 0x89605d58554f49 24 (P 0x7b75706d67666552) D),(P 0x827e7d787069666160),(P 0x8785837e7b7675666564),(P 0x8685a287847e7c76756664605f5e5d)]

theorem checkHp1_p33_11_54 : checkKAll (33) (98) 11 54 (Nat.land 0x5025000840908105224804 (rangeMask 11 54)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 54)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 54)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_54 = true := by rfl

def hp1Cert_p33_11_59 : List CertTree :=
[(B 0x5c 24 (P 0xaba09f827e7b716b) D),(B 0x786361 24 (P 0x827e7b6b) D),(B 0x6d6c 24 (P 0x6b68) D),(B 0xa1a0817b76716f6865615e5d 32 D (P 0x64)),(B 0x8783827e7d7c6f67615e5d 24 (P 0x7271655c) D),(P 0x8380a29c9989847e767566605d58)]

theorem checkHp1_p33_11_59 : checkKAll (33) (103) 11 59 (Nat.land 0x5025000840908105224804 (rangeMask 11 59)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_59 = true := by rfl

def hp1Cert_p33_11_72 : List CertTree :=
[(B 0x6f6c5752514e4b 17 (B 0x78757269544f 24 (P 0x85be6856) D) (P 0x857b7266646155544c)),(B 0x786f6c695a55 26 (P 0x7d7b726d67605d) (B 0xafa3867b5e 24 (P 0x826b) D)),(P 0xab817d7b746e6c6462605e59),(P 0x686564615e5c),(P 0x878178766f6e6d6c6964605e),(P 0x6f6d6a68),(B 0x847b7a75726c6663605e 24 (P 0x65) D)]

theorem checkHp1_p33_11_72 : checkKAll (33) (116) 11 72 (Nat.land 0x5025000840908105224804 (rangeMask 11 72)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_72 = true := by rfl

def hp1Cert_p33_11_74 : List CertTree :=
[(B 0x4e443c3a 24 (P 0x7b776b66615c5654524d3e) D),(B 0xa396877875695a524e4b493d3c 24 (P 0x7b77766b5b56553e) D),(P 0x6c),(P 0x7b7776706f6b6362615c)]

theorem checkHp1_p33_11_74 : checkKAll (33) (118) 11 74 (Nat.land 0x5025000840908105224804 (rangeMask 11 74)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_74 = true := by rfl

def hp1Cert_p33_11_77 : List CertTree :=
[(B 0x413c3a 24 (P 0x7b77ab6d6b66574f4ad8cac05652463e) D),(B 0x7869544e 24 (B 0x7e7064beb1b0ab837b6b5c 14 (P 0x52) (P 0x56)) D),(B 0x7d746c64635f5d595554 24 (B 0x836b68 14 (B 0 26 (P 0x58) (B 0 32 (P 0x5e) (B 0 39 D (B 0 59 D (K 0))))) (P 0x56)) D),(P 0x7b6b68635f5c54),(B 0x6c 21 (P 0x96837b746e605f5953) (B 0x7b73656462be9b877d6e5f53 14 (P 0x51) (P 0x86))),(B 0x413c3a 24 (B 0x736eaf6b62615f52d8cabe837b775c564d463e 17 (B 0x5d54 21 (B 0 26 (P 0x7c) (B 0 32 D (B 0 39 D (B 0 47 (P 0x67) (B 0 59 D (B 0 72 (P 0x4e) (X 0 LeafCert.inExtraK0))))))) (P 0x53)) (P 0x4f)) D)]

theorem checkHp1_p33_11_77 : checkKAll (33) (121) 11 77 (Nat.land 0x5025000840908105224804 (rangeMask 11 77)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_77 = true := by rfl

def hp1Cert_p33_11_84 : List CertTree :=
[(B 0x6c605d574e49 17 (P 0x726663615e4b) (B 0x55 77 (P 0x534c) (B 0x584c 54 (P 0xadac98836f5b) (B 0x66 24 (P 0x8173afae6f685c) (B 0 74 (P 0x7b73716f655b52) (B 0x52 72 (P 0x6463615e51) (B 0x64 26 (P 0x676354) (P 0x9e8254)))))))),(P 0x6c66636160),(P 0x76746867646259585755),(B 0x7e7b6c665d5b57554e4c 39 (P 0x7067615856) (B 0x67 54 (P 0x767065) (P 0x76747263))),(P 0x6463605d5b575554),(P 0x5f),(P 0x67656463605d5b),(P 0x6c6764),(B 0x756f66605754514e4c48 47 (P 0x5f) (P 0x9c7b7872b0a782)),(P 0x807b686766625d5b585755),(P 0x6f6e6764625d534e)]

theorem checkHp1_p33_11_84 : checkKAll (33) (128) 11 84 (Nat.land 0x5025000840908105224804 (rangeMask 11 84)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 84)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 84)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_84 = true := by rfl

def hp1Cert_p33_11_86 : List CertTree :=
[(B 0x5d5c59574e4a 24 (B 0x77ab6b56 17 (P 0x7863) (P 0x5b4c)) D),(B 0x695a5945433c38 24 (P 0x3e) D),(B 0x6859524a49454341 24 (P 0x533e) D),(B 0x594a4543413c 24 (P 0x623e) D)]

theorem checkHp1_p33_11_86 : checkKAll (33) (130) 11 86 (Nat.land 0x5025000840908105224804 (rangeMask 11 86)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_11_86 = true := by rfl

def hp0Cert_p33_11 : List (List CertTree) := [hp1Cert_p33_11_24,hp1Cert_p33_11_26,hp1Cert_p33_11_32,hp1Cert_p33_11_39,hp1Cert_p33_11_47,hp1Cert_p33_11_54,hp1Cert_p33_11_59,hp1Cert_p33_11_72,hp1Cert_p33_11_74,hp1Cert_p33_11_77,hp1Cert_p33_11_84,hp1Cert_p33_11_86]

theorem checkHp0_p33_11 : checkHp0Cert (33) 0x5025000840908105224804 11 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [14,17,21,24,26,32,39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_11 = true := by
  unfold hp0Cert_p33_11
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_39 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_11_86 ?_
  rfl

def hp1Cert_p33_14_24 : List CertTree :=
[(P 0x85),(P 0x85)]

theorem checkHp1_p33_14_24 : checkKAll (33) (71) 14 24 (Nat.land 0x5025000840908105224804 (rangeMask 14 24)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_24 = true := by rfl

def hp1Cert_p33_14_26 : List CertTree :=
[]

theorem checkHp1_p33_14_26 : checkKAll (33) (73) 14 26 (Nat.land 0x5025000840908105224804 (rangeMask 14 26)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 26)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 26)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_26 = true := by rfl

def hp1Cert_p33_14_32 : List CertTree :=
[(B 0x898078756e60 24 (P 0x6b6663) D),(P 0x68),(B 0x9d817c7572a385827b78776e6764 24 (P 0x66) D)]

theorem checkHp1_p33_14_32 : checkKAll (33) (79) 14 32 (Nat.land 0x5025000840908105224804 (rangeMask 14 32)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_32 = true := by rfl

def hp1Cert_p33_14_39 : List CertTree :=
[(B 0x9e78 24 (P 0x81) D),(P 0x7e7d65),(P 0x866b6766),(P 0x8887856967)]

theorem checkHp1_p33_14_39 : checkKAll (33) (86) 14 39 (Nat.land 0x5025000840908105224804 (rangeMask 14 39)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_39 = true := by rfl

def hp1Cert_p33_14_44 : List CertTree :=
[(B 0x858378706d6b 24 (P 0x71) D),(P 0x847675),(P 0x6c6b686766),(P 0xa8898685837a6f6c67625d58)]

theorem checkHp1_p33_14_44 : checkKAll (33) (91) 14 44 (Nat.land 0x5025000840908105224804 (rangeMask 14 44)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_44 = true := by rfl

def hp1Cert_p33_14_54 : List CertTree :=
[(B 0x70afac848375696663605e5d 24 (P 0x81) D),(P 0x817f75706d6b5c5b58),(B 0xa08986827d7b6f6c64605b58 24 (P 0x74726d6866) D),(P 0x6e6d),(B 0x89867e7a6f6d6763605d5b58 24 (P 0x807f767066) D)]

theorem checkHp1_p33_14_54 : checkKAll (33) (101) 14 54 (Nat.land 0x5025000840908105224804 (rangeMask 14 54)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 54)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_54 = true := by rfl

def hp1Cert_p33_14_59 : List CertTree :=
[(B 0xb2827f7869645c 24 (P 0x85757168) D),(P 0x8f8776716f6a6766),(P 0x9385817f7e7c7b7572706b68666561605e5c57),(P 0x898381777167666361)]

theorem checkHp1_p33_14_59 : checkKAll (33) (106) 14 59 (Nat.land 0x5025000840908105224804 (rangeMask 14 59)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_59 = true := by rfl

def hp1Cert_p33_14_72 : List CertTree :=
[(B 0x6c574e4b3c 24 (B 0x7875726b69d6cf7b56554947 21 (P 0x848381625f) (P 0x81656258)) D),(P 0x84837d766c67666462615f413c),(P 0x65646261474642)]

theorem checkHp1_p33_14_72 : checkKAll (33) (119) 14 72 (Nat.land 0x5025000840908105224804 (rangeMask 14 72)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_72 = true := by rfl

def hp1Cert_p33_14_74 : List CertTree :=
[(B 0x7d5a514d4b3f3a37 24 (B 0x7b7877757066615c56524f3b 21 (P 0x53) (P 0x847162)) D),(P 0x756f6e6866),(B 0xae817b7775706b66615c575652514f4d48 26 (P 0x6746) (P 0x726c)),(B 0x6c574e4d49423c 24 (P 0xd87b6b5c56443e) D)]

theorem checkHp1_p33_14_74 : checkKAll (33) (121) 14 74 (Nat.land 0x5025000840908105224804 (rangeMask 14 74)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_74 = true := by rfl

def hp1Cert_p33_14_77 : List CertTree :=
[(B 0x413f37 24 (B 0xc0bf9f7875706d6b66615756524f3e 21 (P 0x50) (P 0x84)) D),(B 0x7d7c756f6e6766605f57 17 (B 0x61 26 (P 0x58) (B 0 32 D (B 0 39 D (B 0 59 D (B 0 24 (K 0) D))))) (P 0x847661)),(B 0x816b6867665f57 17 (B 0x7775 39 D (B 0x62 54 (B 0x6f60 26 D (B 0 32 D (B 0 59 D (X 0 LeafCert.inExtraK0)))) (P 0x7e60))) (P 0x7256)),(B 0xac6c665752 21 (P 0x837d7c7b78756f5f53) (P 0x83785f53)),(B 0x413f37 24 (B 0xc2a17f7775706d6b66615c5756524f3e 21 (P 0x50) (P 0x81)) D)]

theorem checkHp1_p33_14_77 : checkKAll (33) (124) 14 77 (Nat.land 0x5025000840908105224804 (rangeMask 14 77)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_77 = true := by rfl

def hp1Cert_p33_14_84 : List CertTree :=
[(B 0x6957484543403f 32 (P 0x87848270c4c2c1bf63615a) (B 0x6351 26 (P 0x726f6c6661) (B 0x55 72 (P 0x6c6a6766646160) (P 0x9e82786d666461544f4b)))),(P 0x837d6e66605f),(P 0x867f7770c0aeab756b6661605c5756524c),(P 0x7573726f6c67666463605d),(P 0x928773706dc1b2b0a184756e6966605a57),(P 0x7a7774726f6c6a60),(B 0xa9a77e7c605e5d5b 39 (P 0x8584ad67) (B 0xa38567 24 (P 0x807f76) (P 0x62))),(B 0xa9897e7c605e5d5b 39 (P 0x8584ad67) (B 0xa38567 24 (P 0x807f76) (P 0x62))),(B 0x7774726f6c6a60 24 (P 0x6261) (B 0x7161 54 (P 0x8980) (B 0x8480 44 (P 0x5d) (B 0x66 21 (P 0x5f) (K 0))))),(P 0x7573726f6c67666463605d),(B 0x605756524c 21 (P 0x686662595850) (B 0x867b776865 32 (P 0x6966625a51) (B 0x5b51 39 (P 0x6c6b62) (B 0x62 54 (P 0x807a71) (B 0x8071 44 (P 0x5d) (B 0x66 26 D (B 0 72 D (B 0 59 (K 0x6158) (K 0x6158))))))))),(P 0x837d6e66605f)]

theorem checkHp1_p33_14_84 : checkKAll (33) (131) 14 84 (Nat.land 0x5025000840908105224804 (rangeMask 14 84)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 84)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_84 = true := by rfl

def hp1Cert_p33_14_86 : List CertTree :=
[(B 0x69635c5957514a484341 24 (P 0x6b6447) D),(P 0x66),(B 0x675f5957514a4843413f 24 (P 0x473e) D),(B 0x5c59574a484341 26 D (B 0x55 24 (P 0x6f6b6647) (B 0x6b 72 D (B 0x72 17 (P 0x84827f78756d69666461544b40) (B 0x8264605e4c40 21 (P 0x44) (B 0 77 (B 0x6e5f46 32 (P 0x5a) (P 0x837c73514f)) (P 0x837c7a75666146)))))))]

theorem checkHp1_p33_14_86 : checkKAll (33) (133) 14 86 (Nat.land 0x5025000840908105224804 (rangeMask 14 86)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 86)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_14_86 = true := by rfl

def hp0Cert_p33_14 : List (List CertTree) := [hp1Cert_p33_14_24,hp1Cert_p33_14_26,hp1Cert_p33_14_32,hp1Cert_p33_14_39,hp1Cert_p33_14_44,hp1Cert_p33_14_54,hp1Cert_p33_14_59,hp1Cert_p33_14_72,hp1Cert_p33_14_74,hp1Cert_p33_14_77,hp1Cert_p33_14_84,hp1Cert_p33_14_86]

theorem checkHp0_p33_14 : checkHp0Cert (33) 0x5025000840908105224804 14 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [17,21,24,26,32,39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_14 = true := by
  unfold hp0Cert_p33_14
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_44 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_14_86 ?_
  rfl

def hp1Cert_p33_17_24 : List CertTree :=
[(P 0x67)]

theorem checkHp1_p33_17_24 : checkKAll (33) (74) 17 24 (Nat.land 0x5025000840908105224804 (rangeMask 17 24)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_24 = true := by rfl

def hp1Cert_p33_17_26 : List CertTree :=
[(P 0x7371706c6b64)]

theorem checkHp1_p33_17_26 : checkKAll (33) (76) 17 26 (Nat.land 0x5025000840908105224804 (rangeMask 17 26)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 26)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 26)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_26 = true := by rfl

def hp1Cert_p33_17_32 : List CertTree :=
[(P 0x87),(P 0x7372706e6d6967)]

theorem checkHp1_p33_17_32 : checkKAll (33) (82) 17 32 (Nat.land 0x5025000840908105224804 (rangeMask 17 32)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_32 = true := by rfl

def hp1Cert_p33_17_39 : List CertTree :=
[(P 0x817f62605e),(P 0x7f73726f6d6a696761605e)]

theorem checkHp1_p33_17_39 : checkKAll (33) (89) 17 39 (Nat.land 0x5025000840908105224804 (rangeMask 17 39)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_39 = true := by rfl

def hp1Cert_p33_17_44 : List CertTree :=
[(P 0x8778),(P 0x6f6b6963),(P 0x83817865605a55)]

theorem checkHp1_p33_17_44 : checkKAll (33) (94) 17 44 (Nat.land 0x5025000840908105224804 (rangeMask 17 44)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 44)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_44 = true := by rfl

def hp1Cert_p33_17_47 : List CertTree :=
[(P 0x7e78767472716e6a69),(P 0x81787675),(B 0x8378695f5a52 24 (P 0x817b716b5b56) D)]

theorem checkHp1_p33_17_47 : checkKAll (33) (97) 17 47 (Nat.land 0x5025000840908105224804 (rangeMask 17 47)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_47 = true := by rfl

def hp1Cert_p33_17_54 : List CertTree :=
[(P 0x84837671706f),(P 0x7d7b7673726f6c),(P 0x7e7672),(P 0x7e7672)]

theorem checkHp1_p33_17_54 : checkKAll (33) (104) 17 54 (Nat.land 0x5025000840908105224804 (rangeMask 17 54)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_54 = true := by rfl

def hp1Cert_p33_17_59 : List CertTree :=
[(P 0x8778726e6a69),(P 0x84837f7d7b78756b69686563615e5c5a5554),(P 0x86847f77766f696664)]

theorem checkHp1_p33_17_59 : checkKAll (33) (109) 17 59 (Nat.land 0x5025000840908105224804 (rangeMask 17 59)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_59 = true := by rfl

def hp1Cert_p33_17_72 : List CertTree :=
[(B 0x6e6c62605f5e555351 24 (P 0x5b52) D),(P 0x62605e4440)]

theorem checkHp1_p33_17_72 : checkKAll (33) (122) 17 72 (Nat.land 0x5025000840908105224804 (rangeMask 17 72)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_72 = true := by rfl

def hp1Cert_p33_17_74 : List CertTree :=
[(P 0x786e6a69686463),(B 0xb8b17d787775706b695c5a5654524f4d4b49 47 (B 0x71 44 (B 0 26 D (B 0 32 D (B 0 39 D (B 0 54 (B 0 59 D (K 0)) (P 0x63))))) (P 0x85)) (P 0x8471)),(B 0x756c5a4e4d4b493c37 24 (P 0x3b) D)]

theorem checkHp1_p33_17_74 : checkKAll (33) (124) 17 74 (Nat.land 0x5025000840908105224804 (rangeMask 17 74)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 74)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 74)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_74 = true := by rfl

def hp1Cert_p33_17_77 : List CertTree :=
[(B 0x6e69675f5a55 24 (P 0x626156) D),(P 0x81a69f837c756b6967615f5c5a585654),(P 0x83817b786c696765605f5a55),(B 0x7570695a54523d 24 (B 0x7c78776b5c56 21 (P 0x50) (P 0x8467)) D)]

theorem checkHp1_p33_17_77 : checkKAll (33) (127) 17 77 (Nat.land 0x5025000840908105224804 (rangeMask 17 77)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_77 = true := by rfl

def hp1Cert_p33_17_84 : List CertTree :=
[(B 0x75706966615a 26 (P 0x5d) (P 0x78766c67)),(P 0x75706966646261),(B 0x6c554f 24 (P 0x5c5a52) (B 0 39 (P 0x7774736b6158) (B 0x61 44 (P 0x706f665d) (B 0x7566 72 (P 0x7872695d5a58) (B 0xbf867e635d58 54 (P 0x72706f) (B 0x7f 32 (P 0x6951) (B 0x5a 47 (P 0x69) (B 0x726967 74 (X 0x4c LeafCert.inExtraK0) (X 0x4c LeafCert.inExtraK0))))))))),(B 0x847f787570696463615e5a5554 59 (P 0x866d) (B 0x6d 24 D (B 0 39 D (B 0 47 D (P 0x81))))),(P 0x787570696664615e5a),(P 0x69),(P 0x706a6966646361),(P 0x706a6966646361),(P 0x6c69666463615e),(P 0x706c69666461605e5a),(P 0x867b7775706968665a5655544f),(P 0x7574696766656261)]

theorem checkHp1_p33_17_84 : checkKAll (33) (134) 17 84 (Nat.land 0x5025000840908105224804 (rangeMask 17 84)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 84)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_84 = true := by rfl

def hp1Cert_p33_17_86 : List CertTree :=
[(B 0x504342 24 (P 0x4744) D),(P 0x78776b6963615a59),(B 0x5c594a4843 24 (P 0x47) (B 0x6b52 26 (P 0x7a6c55544b) (B 0x847572706966615a544b 21 (P 0x44) (P 0x8381))))]

theorem checkHp1_p33_17_86 : checkKAll (33) (136) 17 86 (Nat.land 0x5025000840908105224804 (rangeMask 17 86)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_17_86 = true := by rfl

def hp0Cert_p33_17 : List (List CertTree) := [hp1Cert_p33_17_24,hp1Cert_p33_17_26,hp1Cert_p33_17_32,hp1Cert_p33_17_39,hp1Cert_p33_17_44,hp1Cert_p33_17_47,hp1Cert_p33_17_54,hp1Cert_p33_17_59,hp1Cert_p33_17_72,hp1Cert_p33_17_74,hp1Cert_p33_17_77,hp1Cert_p33_17_84,hp1Cert_p33_17_86]

theorem checkHp0_p33_17 : checkHp0Cert (33) 0x5025000840908105224804 17 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [21,24,26,32,39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_17 = true := by
  unfold hp0Cert_p33_17
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_17_86 ?_
  rfl

def hp0Cert_p33_21 : List (List CertTree) :=
[[],[(P 0x8180)],[(B 0x6f 26 (X 0 LeafCert.inExtraK0) (P 0x85))],[(P 0x7270b29e928f8783807e7d7b77746e6b6866655f595853)],[(P 0xa495878483807d74716e6b686564625e),(P 0x8782817b7672716e)],[(P 0x81ac8683807d7b716e6b686562615f5e5c)],[],[(P 0xa7878683807d7b7774716e6865625f59565352504f4d464140),(P 0x6c)],[(P 0x9e908786807d7b7774716e6865625f59565352504a494644),(B 0xab7d7b726e6a6764635f5d59 32 (B 0x80 39 D (B 0 47 D (B 0 24 (X 0 LeafCert.inExtraK0) D))) (P 0x8380)),(P 0x96876e69675f),(P 0xb3b2a39694857e7775736e6c67655f595350),(P 0x6e),(P 0xb3b2a39694857e7775736e6c67655f595350),(P 0x837d7b6e6a6764605f5d59)],[(P 0x86776c686766),(P 0x756f6e6c67666560)],[(B 0x6b686564625f56555347 39 (P 0x7061) (P 0x837a61)),(P 0x6f45)]]

theorem checkHp0_p33_21 : checkHp0Cert (33) 0x5025000840908105224804 21 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [24,26,32,39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_21 = true := by rfl

def hp1Cert_p33_24_26 : List CertTree :=
[]

theorem checkHp1_p33_24_26 : checkKAll (33) (83) 24 26 (Nat.land 0x5025000840908105224804 (rangeMask 24 26)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 26)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 26)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_26 = true := by rfl

def hp1Cert_p33_24_32 : List CertTree :=
[]

theorem checkHp1_p33_24_32 : checkKAll (33) (89) 24 32 (Nat.land 0x5025000840908105224804 (rangeMask 24 32)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_32 = true := by rfl

def hp1Cert_p33_24_39 : List CertTree :=
[(P 0x7d7c75),(P 0x78)]

theorem checkHp1_p33_24_39 : checkKAll (33) (96) 24 39 (Nat.land 0x5025000840908105224804 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_39 = true := by rfl

def hp1Cert_p33_24_44 : List CertTree :=
[(P 0x7d7471),(P 0x6e6b),(P 0x7a75716c6b68)]

theorem checkHp1_p33_24_44 : checkKAll (33) (101) 24 44 (Nat.land 0x5025000840908105224804 (rangeMask 24 44)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_44 = true := by rfl

def hp1Cert_p33_24_47 : List CertTree :=
[(B 0x867e7d76716c 39 (P 0x85827a7572) (B 0x918472 32 D (B 0 44 (X 0x6b LeafCert.inExtraK0) (X 0x6b LeafCert.inExtraK0)))),(P 0x78777671),(P 0x7f7d7c777671),(P 0x82807e7d74716d)]

theorem checkHp1_p33_24_47 : checkKAll (33) (104) 24 47 (Nat.land 0x5025000840908105224804 (rangeMask 24 47)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_47 = true := by rfl

def hp1Cert_p33_24_54 : List CertTree :=
[(P 0x7d766f6c6665),(P 0x80777675),(P 0x80777675747271),(P 0x8d8785828176716f6a)]

theorem checkHp1_p33_24_54 : checkKAll (33) (111) 24 54 (Nat.land 0x5025000840908105224804 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_54 = true := by rfl

def hp1Cert_p33_24_59 : List CertTree :=
[(P 0x88847f7872706e6d6b6968656463615c),(P 0x7a7574716f6d6b67655d5c5b),(K 0x85847f7574716f6d6b67655d5c5b),(P 0x94877d76736d6a),(P 0x99898683766f6665625d5c)]

theorem checkHp1_p33_24_59 : checkKAll (33) (116) 24 59 (Nat.land 0x5025000840908105224804 (rangeMask 24 59)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_59 = true := by rfl

def hp1Cert_p33_24_74 : List CertTree :=
[(P 0x80b1b094878477706e6b69615e5c5a5652514d),(B 0x867e77746c6b655e5c5653524f4d 47 (P 0x7169625b54) (B 0 44 (B 0 54 (X 0xb176 (LeafCert.neitherK0 [(81,[(-9,1),(-8,1),(6,-1),(7,1),(11,2),(12,1)]),(66,[(-9,-1),(6,-1),(11,1)]),(65,[(-9,1)]),(50,[(6,1)]),(35,[(-24,-1)]),(51,[(-8,-1)])])) (P 0x75666258)) (B 0xb16a67 54 (P 0x7566) (P 0x807f75)))),(P 0x746b),(P 0x7c5f5c),(P 0x746b),(B 0x867e77746c6b655e5c5653524f4d 47 (P 0x7169625b54) (B 0 44 (B 0 54 (X 0x7662 (LeafCert.neitherK0 [(81,[(-24,-1),(-4,-1),(6,1),(7,-1),(11,-1)]),(66,[(-9,-1),(6,1)]),(65,[(-9,1),(7,1)]),(50,[(-9,1)]),(35,[(-24,1)]),(51,[(-8,1)])])) (P 0x75666258)) (B 0xb16a67 54 (P 0x7566) (P 0x807f75))))]

theorem checkHp1_p33_24_74 : checkKAll (33) (131) 24 74 (Nat.land 0x5025000840908105224804 (rangeMask 24 74)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_74 = true := by rfl

def hp1Cert_p33_24_77 : List CertTree :=
[(P 0x84837c6e6b686763615f5e5c),(B 0x8683817d77716e6b68625f5c58565352 47 D (P 0x6a)),(P 0x716e6d6b),(P 0x716e6d6b),(P 0x7d74716e6c6b6a686562615f5e5c585352),(P 0x6c6b685d5c),(B 0x7c70b27d7b776e6b5f5c5653524f 32 (P 0x8885847f635e) (P 0x85b8ac7f5e))]

theorem checkHp1_p33_24_77 : checkKAll (33) (134) 24 77 (Nat.land 0x5025000840908105224804 (rangeMask 24 77)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_77 = true := by rfl

def hp1Cert_p33_24_84 : List CertTree :=
[(P 0x706b68),(P 0x86706d6b66),(P 0x756e6d6b6866)]

theorem checkHp1_p33_24_84 : checkKAll (33) (141) 24 84 (Nat.land 0x5025000840908105224804 (rangeMask 24 84)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (peelOutside (141) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_84 = true := by rfl

def hp1Cert_p33_24_86 : List CertTree :=
[(B 0x706b6861 26 D (P 0x7772)),(B 0x6b686462 26 (P 0x6763) (P 0xa39481)),(P 0x6b),(P 0x867e6b6865),(B 0x7b776b625e59565553524f4a 44 (P 0x7c6a) (B 0x6a 47 D (P 0x887c))),(P 0x86837a777473716b6865625f595655534f4a47)]

theorem checkHp1_p33_24_86 : checkKAll (33) (143) 24 86 (Nat.land 0x5025000840908105224804 (rangeMask 24 86)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 86)) (33))))) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) hp1Cert_p33_24_86 = true := by rfl

def hp0Cert_p33_24 : List (List CertTree) := [hp1Cert_p33_24_26,hp1Cert_p33_24_32,hp1Cert_p33_24_39,hp1Cert_p33_24_44,hp1Cert_p33_24_47,hp1Cert_p33_24_54,hp1Cert_p33_24_59,hp1Cert_p33_24_74,hp1Cert_p33_24_77,hp1Cert_p33_24_84,hp1Cert_p33_24_86]

theorem checkHp0_p33_24 : checkHp0Cert (33) 0x5025000840908105224804 24 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [26,32,39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_24 = true := by
  unfold hp0Cert_p33_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_59 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p33_24_86 ?_
  rfl

def hp0Cert_p33_26 : List (List CertTree) :=
[[(P 0x7b7875726f6c6763),(P 0x857e6f6c6a67),(P 0x756f6c6766),(P 0x7b76716c6867646362),(P 0x625f5d)],[]]

theorem checkHp0_p33_26 : checkHp0Cert (33) 0x5025000840908105224804 26 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [32,39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_26 = true := by rfl

def hp0Cert_p33_32 : List (List CertTree) :=
[[(P 0x87847f78757372706964635e5a),(P 0x878684817875726f6c6b696463605a58575451),(P 0x8f8e8782817270696463605e),(P 0x706f6d69),(P 0x756f6d6c),(P 0x7b7875726f6c6b696463605a58575451),(P 0x7b77756d696864635e),(P 0x5f5e5a)],[(B 0x817572706b69635c5a595552 44 D (P 0x9084))]]

theorem checkHp0_p33_32 : checkHp0Cert (33) 0x5025000840908105224804 32 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [39,44,47,54,59,72,74,77,84,86] hp0Cert_p33_32 = true := by rfl

def hp0Cert_p33_39 : List (List CertTree) :=
[[(P 0x7d7a7472706f6b666561),(P 0x767572706f6b),(P 0x757271706f),(P 0x7b7a7572706b6a6665)],[(B 0x817a777064615c59 47 (P 0x7d78725e) (P 0x878275725e))]]

theorem checkHp0_p33_39 : checkHp0Cert (33) 0x5025000840908105224804 39 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [44,47,54,59,72,74,77,84,86] hp0Cert_p33_39 = true := by rfl

def hp0Cert_p33_44 : List (List CertTree) :=
[[(P 0x86847e7d7572706f6d6c6966605e5d),(P 0x7a7671),(B 0x7e7b6f6d6c6a 54 (X 0 (LeafCert.neitherK0 [(95,[(-4,1),(-3,1),(6,1),(7,2),(11,1),(12,-1)]),(81,[(-3,1),(7,-1),(11,-1)]),(80,[(-3,-1)]),(66,[(7,1)]),(51,[(-8,1)]),(65,[(-4,-1)])])) (P 0x7f71)),(P 0x777573726f6c),(P 0x7b7671)],[]]

theorem checkHp0_p33_44 : checkHp0Cert (33) 0x5025000840908105224804 44 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [47,54,59,72,74,77,84,86] hp0Cert_p33_44 = true := by rfl

def hp0Cert_p33_47 : List (List CertTree) :=
[[(P 0x7e7a74726f6d69),(P 0x77767473726f6d6c6a69),(P 0x77767473726f6d6c6a69),(P 0x84807c7b77726d),(P 0x6e6d69)],[(P 0x908784827472706f6d6b6964)]]

theorem checkHp0_p33_47 : checkHp0Cert (33) 0x5025000840908105224804 47 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [54,59,72,74,77,84,86] hp0Cert_p33_47 = true := by rfl

def hp0Cert_p33_54 : List (List CertTree) :=
[[(P 0x807f7a7572706f6d),(P 0x7b7a76757472)],[(P 0x838281757472706d6b60)]]

theorem checkHp0_p33_54 : checkHp0Cert (33) 0x5025000840908105224804 54 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [59,72,74,77,84,86] hp0Cert_p33_54 = true := by rfl

def hp0Cert_p33_59 : List (List CertTree) :=
[[(P 0x6b),(B 0x807f7c7b 72 D (K 0)),(P 0x7e7d)],[(B 0x7a7574706d 72 D (P 0x858382))]]

theorem checkHp0_p33_59 : checkHp0Cert (33) 0x5025000840908105224804 59 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [72,74,77,84,86] hp0Cert_p33_59 = true := by rfl

def hp0Cert_p33_72 : List (List CertTree) :=
[[]]

theorem checkHp0_p33_72 : checkHp0Cert (33) 0x5025000840908105224804 72 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [74,77,84,86] hp0Cert_p33_72 = true := by rfl

def hp0Cert_p33_74 : List (List CertTree) :=
[[(P 0x73)],[]]

theorem checkHp0_p33_74 : checkHp0Cert (33) 0x5025000840908105224804 74 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [77,84,86] hp0Cert_p33_74 = true := by rfl

def hp0Cert_p33_77 : List (List CertTree) :=
[[],[]]

theorem checkHp0_p33_77 : checkHp0Cert (33) 0x5025000840908105224804 77 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [84,86] hp0Cert_p33_77 = true := by rfl

def hp0Cert_p33_84 : List (List CertTree) :=
[[]]

theorem checkHp0_p33_84 : checkHp0Cert (33) 0x5025000840908105224804 84 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [86] hp0Cert_p33_84 = true := by rfl

def hp0Cert_p33_86 : List (List CertTree) :=
[]

theorem checkHp0_p33_86 : checkHp0Cert (33) 0x5025000840908105224804 86 (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) [] hp0Cert_p33_86 = true := by rfl

def treeCert_p33 : List (List (List CertTree)) := [hp0Cert_p33_2,hp0Cert_p33_11,hp0Cert_p33_14,hp0Cert_p33_17,hp0Cert_p33_21,hp0Cert_p33_24,hp0Cert_p33_26,hp0Cert_p33_32,hp0Cert_p33_39,hp0Cert_p33_44,hp0Cert_p33_47,hp0Cert_p33_54,hp0Cert_p33_59,hp0Cert_p33_72,hp0Cert_p33_74,hp0Cert_p33_77,hp0Cert_p33_84,hp0Cert_p33_86]

theorem checkTree_p33 : checkForSCert (33) (inExtraK0 (33)) (inExtra (33)) (inLoss (33)) treeCert_p33 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(33 : Int))) = 0x5025000840908105224804 := by rfl
  have hA : (Nat.land 0x5025000840908105224804 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x5025000840908105224804 = [2,11,14,17,21,24,26,32,39,44,47,54,59,72,74,77,84,86] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p33
  refine checkForSCertLoop_cons checkHp0_p33_2 ?_
  refine checkForSCertLoop_cons checkHp0_p33_11 ?_
  refine checkForSCertLoop_cons checkHp0_p33_14 ?_
  refine checkForSCertLoop_cons checkHp0_p33_17 ?_
  refine checkForSCertLoop_cons checkHp0_p33_21 ?_
  refine checkForSCertLoop_cons checkHp0_p33_24 ?_
  refine checkForSCertLoop_cons checkHp0_p33_26 ?_
  refine checkForSCertLoop_cons checkHp0_p33_32 ?_
  refine checkForSCertLoop_cons checkHp0_p33_39 ?_
  refine checkForSCertLoop_cons checkHp0_p33_44 ?_
  refine checkForSCertLoop_cons checkHp0_p33_47 ?_
  refine checkForSCertLoop_cons checkHp0_p33_54 ?_
  refine checkForSCertLoop_cons checkHp0_p33_59 ?_
  refine checkForSCertLoop_cons checkHp0_p33_72 ?_
  refine checkForSCertLoop_cons checkHp0_p33_74 ?_
  refine checkForSCertLoop_cons checkHp0_p33_77 ?_
  refine checkForSCertLoop_cons checkHp0_p33_84 ?_
  refine checkForSCertLoop_cons checkHp0_p33_86 ?_
  rfl

end Gk04
