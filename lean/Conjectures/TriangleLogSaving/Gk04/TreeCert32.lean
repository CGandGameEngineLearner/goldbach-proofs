import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p15_11_15 : List CertTree :=
[]

theorem checkHp1_p15_11_15 : checkKAll (15) (41) 11 15 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 15)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_15 = true := by rfl

def hp1Cert_p15_11_17 : List CertTree :=
[]

theorem checkHp1_p15_11_17 : checkKAll (15) (43) 11 17 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 17)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 17)) (peelOutside (43) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 17)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_17 = true := by rfl

def hp1Cert_p15_11_24 : List CertTree :=
[]

theorem checkHp1_p15_11_24 : checkKAll (15) (50) 11 24 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 24)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 24)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_24 = true := by rfl

def hp1Cert_p15_11_29 : List CertTree :=
[]

theorem checkHp1_p15_11_29 : checkKAll (15) (55) 11 29 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 29)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (peelOutside (55) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_29 = true := by rfl

def hp1Cert_p15_11_32 : List CertTree :=
[]

theorem checkHp1_p15_11_32 : checkKAll (15) (58) 11 32 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 32)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (peelOutside (58) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_32 = true := by rfl

def hp1Cert_p15_11_35 : List CertTree :=
[(P 0x91847e7c75736764605d),(P 0x7b77736c),(P 0x947d7c75736e6764605d)]

theorem checkHp1_p15_11_35 : checkKAll (15) (61) 11 35 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 35)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_35 = true := by rfl

def hp1Cert_p15_11_39 : List CertTree :=
[(P 0x68),(P 0x75706f6e)]

theorem checkHp1_p15_11_39 : checkKAll (15) (65) 11 39 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 39)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 39)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 39)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_39 = true := by rfl

def hp1Cert_p15_11_42 : List CertTree :=
[(B 0x7e61605d 24 (P 0x7d7371706563) (B 0x7b756763 15 (P 0x55) (P 0x73726f6c))),(B 0x7b7a77706c6865 14 (P 0x80) (P 0x7e)),(P 0x7271706f),(P 0x7271706f),(P 0x7b77766c),(P 0x7e7d7b736c6b695d),(B 0x80605d 17 (B 0x977b77757264 29 (P 0x5e) (P 0x61)) (P 0x57))]

theorem checkHp1_p15_11_42 : checkKAll (15) (68) 11 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 42)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_42 = true := by rfl

def hp1Cert_p15_11_44 : List CertTree :=
[(P 0x67626160),(P 0x7c736d6c6b6462605d)]

theorem checkHp1_p15_11_44 : checkKAll (15) (70) 11 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 44)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (peelOutside (70) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_44 = true := by rfl

def hp1Cert_p15_11_50 : List CertTree :=
[(B 0x7a785d5a58 15 (P 0x6b4d) (B 0x6c67645c 17 (P 0x8e7b76) (B 0x76 24 (P 0x56) (B 0 42 (B 0x6051 39 (B 0x7354 32 (P 0x5b) (B 0 44 (X 0 LeafCert.inExtraK0) (P 0x4f))) (P 0x6554)) D)))),(P 0x7b7a736b685d),(P 0x706e),(P 0x727167),(B 0x786f6e6c6764605d5c5855 24 (B 0x7d65 17 D (B 0 29 (B 0 32 (X 0 LeafCert.inExtraK0) (P 0x6a)) (P 0x72))) (P 0x7765)),(B 0x6e 32 D (P 0x7c))]

theorem checkHp1_p15_11_50 : checkKAll (15) (76) 11 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 50)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_50 = true := by rfl

def hp1Cert_p15_11_51 : List CertTree :=
[(P 0x726c69),(P 0x65645a),(B 0x7b786c69 35 (P 0x6b5b) (P 0x7c73645b)),(P 0x7a746d6b6962615a),(B 0x75695a55 14 (P 0x4e) (B 0x7d6e645b 24 (P 0x595857) (P 0x8d8072666558)))]

theorem checkHp1_p15_11_51 : checkKAll (15) (77) 11 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 51)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_51 = true := by rfl

def hp1Cert_p15_11_57 : List CertTree :=
[(B 0x605d51 15 (P 0x68644a46) (B 0x6f6c5546 24 (P 0x7d73615f595654) D)),(B 0x7b7a776c6861605d4a 35 (P 0x58) (P 0x7e6b)),(B 0x6d67 24 (P 0x7671) D),(P 0x7f7e71706c6160),(P 0x695a),(B 0x9a786e6c605d5855514e4c 17 (P 0x7d7769) (P 0x7d6964)),(P 0x6967)]

theorem checkHp1_p15_11_57 : checkKAll (15) (83) 11 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 57)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_57 = true := by rfl

def hp1Cert_p15_11_59 : List CertTree :=
[(B 0x6c5d5a55514f4e 17 (B 0x6160 24 (P 0x6d6750) (P 0x737067645c53)) (P 0x6d6749)),(P 0x6c6b),(P 0x6d5853),(P 0x6b65),(B 0x7d717065645c5b5a53514f 32 (P 0x58) (P 0x7ca37367)),(B 0x706d69655c5a53524f 42 (P 0x6254) (P 0x6b54))]

theorem checkHp1_p15_11_59 : checkKAll (15) (85) 11 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 59)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_59 = true := by rfl

def hp1Cert_p15_11_65 : List CertTree :=
[(B 0x5f5d5a5854 15 (P 0x675c504d) (B 0x5b4d 57 (P 0x6c6b6051) (B 0x73 24 (P 0x675956) (B 0x56 42 (B 0x7e7b60 39 (P 0x65) (P 0x63)) D)))),(B 0x7a5f5c5a58 42 (B 0x6864605d51 24 (P 0x56) (B 0x74 35 (P 0x61) (B 0x61 17 D (B 0 29 D (B 0 32 D (B 0 39 (P 0x63) (B 0 44 D (B 0 51 D (B 0 59 D (X 0 LeafCert.inExtraK0)))))))))) (P 0x7b686460)),(P 0x52514d),(B 0x7d6e655d5a58 35 (P 0x61) (B 0x7467 29 (P 0x5b) (P 0x72))),(B 0x7f6e6b5f5a 32 (P 0x766a5b) (P 0x736a67615b)),(P 0x706e6b6a5f),(P 0x6e6b685f),(B 0x9a7f6e6b6a5f 35 D (P 0x64)),(B 0x78716e69665f5a564d 42 (P 0x5c54) D),(B 0x6f6c605f5d5855 24 (P 0x756e6556) D),(B 0x705f5a5655514d 42 (P 0x655d) (B 0x6d6b5d 24 (P 0x53) D))]

theorem checkHp1_p15_11_65 : checkKAll (15) (91) 11 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 65)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_65 = true := by rfl

def hp1Cert_p15_11_66 : List CertTree :=
[(B 0x69 15 (P 0x6c6b68645e) (B 0x645e 24 (B 0x67 50 (P 0x807a) (P 0x7d)) (P 0x6d67))),(B 0x6b696864 29 (P 0x70) (P 0x6c)),(B 0x6966605d5a5854 35 (P 0x726c63) (P 0x9d78)),(P 0x56554b),(P 0x716c696660),(P 0x6963),(P 0x7367666361605a58),(P 0x665b5a55),(P 0x78706d646261605e5d5a55),(P 0x736e67666463605c5a55),(B 0x7b6c695a4846 24 (P 0x59575649) D),(B 0x7769655c5a53524b4846 39 (P 0x5f57) (B 0x6d6057 24 (P 0x49) (P 0x877e66))),(B 0x695f5a4b4846 15 (P 0x41) (B 0x6e4d 24 (P 0x4a) (B 0x644cb87d56 39 (P 0x5957) (P 0x745857))))]

theorem checkHp1_p15_11_66 : checkKAll (15) (92) 11 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 66)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_66 = true := by rfl

def hp1Cert_p15_11_71 : List CertTree :=
[(B 0x5d594e3f 15 (P 0x64564a4738) (B 0x4746 57 (P 0x9c7bad7e6f6c60514542) (B 0x42 66 (P 0x64574839) (B 0x5a 24 (P 0x645f5352515041) (B 0 42 (B 0x6f686051 65 (P 0x7e7a6556) (B 0x7e7b776155b1afae56 17 D (P 0x49))) D))))),(B 0x59524b 65 D (B 0x68564d 59 (P 0x534f) (B 0x615d4f 39 (P 0x5f) (P 0x7e)))),(B 0x7d6e615f5d5a52 42 (P 0x626051) (P 0x7560)),(B 0x5d5a59555247 42 (B 0x7e6f68 17 (P 0x535149) (P 0x626160ae5651)) D),(B 0x76665d5a594b 35 (P 0x61605e5b4c) (P 0x6a67655b58524c)),(P 0x7f76706765615d5b5a595150),(P 0x75746e61605f5a5552),(P 0x62615352),(B 0xaf7473615d5a59 42 (P 0x5451) D),(P 0x6a6765615d5b5a5958524c4b),(P 0xa27a756b6966615d5a5950),(B 0x68595247 57 (P 0x6561605d5c514e4542) (B 0x5a42 17 (P 0x7f766d6766615756554f4b43) (B 0 42 (P 0x5dbeb6b27b6c5651) (B 0x7b51 24 (P 0x5f5c504441) D)))),(B 0x695a594b48474640 24 (P 0x44) (B 0x50 42 (P 0x56) D))]

theorem checkHp1_p15_11_71 : checkKAll (15) (97) 11 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 71)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_71 = true := by rfl

def t_p15_11_72_0 : CertTree := (B 0x4542 15 (P 0x6561554a3b37) (B 0x6c37 65 (P 0x6e6b61584d3a) (B 0x3d 66 (B 0x6f695d5a5554513c 17 (P 0x6463524f4c) (B 0x6663524f 42 (P 0x6864) (P 0x7b64))) (B 0x55 17 (B 0xa19e6f665d5a54514f4c39 35 (P 0x5e) (P 0x7561)) (B 0 39 (P 0x8c7d7b63605d5a57) (B 0 35 (P 0x8280b2a19e8e7d70695d5a4c49) (B 0 51 (P 0x80756f63605d5a54514f4c4b) (B 0 32 (P 0x63615e5d5b5a54514f4c48) (B 0x755b 42 (P 0x6d64b0a19f9a7e7b6f6b68655d) (B 0x51 24 (P 0x73a7a4a19e9d6e66595650) D))))))))))
theorem ct_p15_11_72_0 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_72_0 = true := by rfl
def t_p15_11_72_1 : CertTree := (B 0x5d555251504e4a3b 50 (P 0x7ea97a6b685c49) (B 0x5c58 29 (P 0x7674736c54) (B 0x54 17 (P 0x6865) (B 0 39 (P 0x7b998b7d65) (B 0x65 24 (P 0x766856) (B 0 44 (P 0x6462) (B 0 42 (B 0x867e68 35 (P 0x5a) (P 0x61)) (P 0x7e7b6860))))))))
theorem ct_p15_11_72_1 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_72_1 = true := by rfl
def t_p15_11_72_2 : CertTree := (P 0x78726c666361605d5a5452514f4e)
theorem ct_p15_11_72_2 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_72_2 = true := by rfl
def t_p15_11_72_3 : CertTree := (B 0x716e5d535251 29 (P 0x7d6c6354) (B 0x6c54 44 (P 0x635e) (B 0x5e 35 (B 0x78745a 17 D (B 0 32 (P 0x6f) (B 0 42 D (B 0 51 (P 0x57) (X 0 LeafCert.inExtraK0))))) (P 0x8f745a))))
theorem ct_p15_11_72_3 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_72_3 = true := by rfl
def t_p15_11_72_4 : CertTree := (B 0x735d 42 (P 0x917f7e776f6c) (B 0x957e64 24 (P 0x61) D))
theorem ct_p15_11_72_4 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_72_4 = true := by rfl
def t_p15_11_72_5 : CertTree := (B 0x759d7d786b695d 24 (P 0x72) (P 0x67))
theorem ct_p15_11_72_5 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_72_5 = true := by rfl
def t_p15_11_72_6 : CertTree := (B 0x807d736e6c63625d54 42 (P 0x51) D)
theorem ct_p15_11_72_6 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_72_6 = true := by rfl
def t_p15_11_72_7 : CertTree := (P 0x71a19d9c7e7b776f6c5d52)
theorem ct_p15_11_72_7 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_72_7 = true := by rfl
def t_p15_11_72_8 : CertTree := (P 0x6b63625d54)
theorem ct_p15_11_72_8 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 44 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_72_8 = true := by rfl
def t_p15_11_72_9 : CertTree := (B 0xa98e7a786c5d4e 24 D (B 0xb56e675c 17 (P 0x7b76646055) (P 0x80605a)))
theorem ct_p15_11_72_9 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 50 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_72_9 = true := by rfl
def t_p15_11_72_10 : CertTree := (P 0x5c535251)
theorem ct_p15_11_72_10 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 59 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_72_10 = true := by rfl
def t_p15_11_72_11 : CertTree := (B 0xb5a95f5d514e4d 17 D (B 0 35 (P 0x9678746e695a) (B 0x6c675a 42 (P 0x6860) (P 0x7b60))))
theorem ct_p15_11_72_11 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_72_11 = true := by rfl
def t_p15_11_72_12 : CertTree := (P 0x78726c696663605d5a5452514f4e)
theorem ct_p15_11_72_12 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_72_12 = true := by rfl
def t_p15_11_72_13 : CertTree := (B 0x594e423f 15 (B 0x52514a4738 65 (P 0x68) (B 0x68564d 29 (P 0x7b6c5d54) (B 0x9c6c54 14 (P 0x45) (B 0x5d 42 (P 0xa17b61) (B 0x61 44 (P 0x62) (P 0x7b64)))))) (B 0x47 29 (B 0x6c5d5452514645433736 42 (P 0x6f65646362) (P 0x6560a7a09e7e)) (B 0x6c 17 (P 0x9c6f) (B 0 66 (P 0x6539) (B 0 24 (B 0xac5f5352515041 42 (P 0x65625d) (P 0x7e6e68)) (B 0 42 (B 0x6f685d 14 (P 0x655346453736) (P 0x636254535246433736)) D))))))
theorem ct_p15_11_72_13 : checkOneKTree (15) (98) 11 72 0x1860a0c14892102c800 0x1000000000000000800 0x1904324860a4c908960224024 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_72_13 = true := by rfl
def hp1Cert_p15_11_72 : List CertTree := [t_p15_11_72_0,t_p15_11_72_1,t_p15_11_72_2,t_p15_11_72_3,t_p15_11_72_4,t_p15_11_72_5,t_p15_11_72_6,t_p15_11_72_7,t_p15_11_72_8,t_p15_11_72_9,t_p15_11_72_10,t_p15_11_72_11,t_p15_11_72_12,t_p15_11_72_13]

theorem checkHp1_p15_11_72 : checkKAll (15) (98) 11 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 72)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_72 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 72)) = 0x1860a0c14892102c800 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) = 0x1000000000000000800 := by rfl
  have hRem : (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (15))))) = 0x1904324860a4c908960224024 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_11_72
  refine checkKAll_of_dirs (cs1 := [t_p15_11_72_7,t_p15_11_72_8,t_p15_11_72_9,t_p15_11_72_10,t_p15_11_72_11,t_p15_11_72_12,t_p15_11_72_13]) (aBits := [14,15,17,24,29,32,35,39]) (bBits := [42,44,50,51,57,59,65,66,71]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_11_72_0 ?_; refine checkKDirList_cons_tree ct_p15_11_72_1 ?_; refine checkKDirList_cons_tree ct_p15_11_72_2 ?_; refine checkKDirList_cons_tree ct_p15_11_72_3 ?_; refine checkKDirList_cons_tree ct_p15_11_72_4 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_11_72_5 ?_; refine checkKDirList_cons_tree ct_p15_11_72_6 ?_; rfl
  · refine checkKDirList_cons_tree ct_p15_11_72_7 ?_; refine checkKDirList_cons_tree ct_p15_11_72_8 ?_; refine checkKDirList_cons_tree ct_p15_11_72_9 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_11_72_10 ?_; refine checkKDirList_cons_tree ct_p15_11_72_11 ?_; refine checkKDirList_cons_tree ct_p15_11_72_12 ?_; refine checkKDirList_cons_tree ct_p15_11_72_13 ?_; rfl

def hp1Cert_p15_11_77 : List CertTree :=
[(B 0x6253 24 (P 0x716e5f59) (B 0x5f 15 (P 0x5c50) (B 0x65 42 (P 0x776b) D))),(B 0x4b 24 (P 0x4a) (B 0x5650 66 (P 0x48) (B 0x4c 71 D (B 0x47 17 D (B 0 32 (P 0x52) (B 0 39 (P 0x59) (B 0 50 (P 0x67a9a48e7d786e685f5a4d49) (B 0 42 (P 0x77685c51) (B 0xa1685c 72 (P 0x7a765d58514e42) (P 0x7b6c5a5842)))))))))),(B 0x62605f5e58535251 59 D (B 0x6d 50 (B 0x64 29 D (P 0x5b)) (P 0x7664))),(B 0xa07d6e5f5d5b5a59564c4b 32 (B 0x7c52 50 D (P 0x7758)) (P 0x7552)),(B 0x5f5d5b5a53 42 (P 0x6b5c51) D),(B 0x7c765f5d5a53 42 (P 0x685c) D),(P 0xa69d7f73705f5d5a),(B 0x5f5d5b5a53 42 (P 0x6b5c51) D),(B 0x625f5a534c4b 17 D (B 0 32 (P 0x52) (B 0 57 (P 0x766f6c605d51) (B 0x51 29 (P 0x7f736a58) (B 0 35 (B 0xaba976736155 59 (P 0x4f) (B 0x5b 24 (P 0x4a) (B 0 42 (P 0x5c) D))) (P 0x9a76735b55)))))),(B 0x6b625f58535251 65 (B 0x9d67 32 (P 0x615e) (P 0x7c6d)) (P 0x6155)),(B 0x5d53514e4c 17 (P 0x62615f) (B 0 71 (P 0x615f5e) (B 0x6243 35 (P 0x7d695a) (B 0 66 D (B 0x7b6c5a 32 (P 0x6752) (B 0x5f52 24 (P 0x75716e594a) (P 0x7a6e4a)))))))]

theorem checkHp1_p15_11_77 : checkKAll (15) (103) 11 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 77)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_77 = true := by rfl

def hp1Cert_p15_11_80 : List CertTree :=
[(B 0x625b 17 (P 0x5e5d) (B 0x58504f 15 (P 0x675d5c4d) (B 0x6b5c 71 (B 0x5d5552 24 (P 0x6556) (B 0 42 (P 0x7768) D)) (P 0x73645d5552)))),(B 0x5c5651 14 (P 0x5f5d53) (B 0x625f5b 39 (P 0x68) (B 0xa168 42 (P 0x6b67) (P 0x6c6b)))),(B 0x5c52515043423e 24 (P 0x5953) (B 0x5f 42 (P 0x6b65) D)),(B 0x5c5b5a585251504b 42 (P 0x6f6b5d56) D),(B 0x615c5a525150 42 (P 0x655d56) D),(B 0x9d7f5f5c5a 32 (P 0x5e) (P 0x5e)),(B 0x70615c5a525150 42 (P 0x56) D),(P 0x625f5c),(B 0x5d5c5a 14 (P 0xa9a66455) (B 0x5855 35 (P 0x7061) (B 0x61 29 (B 0x5b 24 (P 0x56) (B 0 42 (P 0x68) D)) (P 0x7c5b)))),(B 0x5c 14 (P 0x7ba9a6a46c626054) (P 0x6b605d5a585554)),(B 0x6253 72 (P 0x7b6c605d5a5451) (B 0x5d51 15 (P 0x5f5c4d) (B 0x5c 24 (P 0x6556) (B 0 42 (P 0x776f6b) D))))]

theorem checkHp1_p15_11_80 : checkKAll (15) (106) 11 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 80)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_80 = true := by rfl

def t_p15_11_81_0 : CertTree := (B 0x4e3c39 57 (P 0x726f6c605d5a58575554514b45) (B 0 35 (P 0x726f6c63605d5a5755545142) (B 0 32 (P 0x7572605d5a5452514c4b3f) (B 0 77 (P 0x6231) (B 0 15 (P 0x612e) (B 0 17 (P 0x726c605e5d5b5a575452514c4b30) (B 0 72 (P 0x6f5e5d5b5a58575452514f4c4b33) (B 0x6c5d 65 (B 0xc47a4d4c3a 59 (P 0x5e43) (P 0x5e4f4b40)) (B 0x60583d3a 24 (P 0x635f5b595756534a41) (B 0x63 42 (B 0x7e7b6f 59 (P 0x7271615a534f4340) (B 0x737199765a534340 44 (P 0x4f) (P 0x72))) D))))))))))
theorem ct_p15_11_81_0 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_0 = true := by rfl
def t_p15_11_81_1 : CertTree := (B 0x5c5a52 71 (P 0x5955) (B 0x5e5755 65 (P 0x5f5b) (B 0x6b5b 29 (P 0x7e5d) (B 0x5d 17 (P 0x51) (B 0 24 D (B 0 32 (P 0x60) (B 0 35 D (B 0 39 D (B 0 42 (P 0x76) (B 0 44 (B 0 50 (P 0x6a) (B 0 51 (P 0x69) (B 0 57 D (B 0 72 D (X 0 LeafCert.inExtraK0))))) (P 0x6c)))))))))))
theorem ct_p15_11_81_1 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_1 = true := by rfl
def t_p15_11_81_2 : CertTree := (B 0x665a5752514c4b4945 72 (P 0x726c6963605d54) (B 0x605446 24 (P 0x64aba959) (B 0 44 (P 0x645e5d58) (B 0x6c 50 (P 0x7d785e58) (B 0x78 15 (P 0x645e58) (B 0 42 (P 0x7265) D))))))
theorem ct_p15_11_81_2 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_2 = true := by rfl
def t_p15_11_81_3 : CertTree := (B 0x5a44433d39 15 (P 0x5c) (P 0x655e))
theorem ct_p15_11_81_3 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_3 = true := by rfl
def t_p15_11_81_4 : CertTree := (P 0x97927e6c5d5a5857514e4b433d)
theorem ct_p15_11_81_4 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_4 = true := by rfl
def t_p15_11_81_5 : CertTree := (B 0x776f605d5a5854 39 (P 0x59) (P 0x67))
theorem ct_p15_11_81_5 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_5 = true := by rfl
def t_p15_11_81_6 : CertTree := (P 0x7e7d75625b5a595754)
theorem ct_p15_11_81_6 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_6 = true := by rfl
def t_p15_11_81_7 : CertTree := (P 0x68655d5c5b5a58575452514c)
theorem ct_p15_11_81_7 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_7 = true := by rfl
def t_p15_11_81_8 : CertTree := (B 0x7b6b625d5b5a57524c 15 (P 0x746c5553) (P 0x746c4f))
theorem ct_p15_11_81_8 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 44 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_81_8 = true := by rfl
def t_p15_11_81_9 : CertTree := (P 0x78655d5c5b5a585754514c)
theorem ct_p15_11_81_9 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 50 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_81_9 = true := by rfl
def t_p15_11_81_10 : CertTree := (P 0x665d5b5a575452)
theorem ct_p15_11_81_10 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 51 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_81_10 = true := by rfl
def t_p15_11_81_11 : CertTree := (P 0x6b)
theorem ct_p15_11_81_11 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_81_11 = true := by rfl
def t_p15_11_81_12 : CertTree := (B 0x595745433d3936 29 (P 0x4e4b3c) (B 0x5d3c 39 (P 0x7e7d545037) (B 0x545046 15 (P 0x38) (B 0x74 51 (P 0x5c48) (P 0x665248)))))
theorem ct_p15_11_81_12 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_81_12 = true := by rfl
def t_p15_11_81_13 : CertTree := (B 0x756963605d5a5754514c4b4948 29 (P 0x7a) (P 0x7e58))
theorem ct_p15_11_81_13 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_81_13 = true := by rfl
def t_p15_11_81_14 : CertTree := (P 0x5352)
theorem ct_p15_11_81_14 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_81_14 = true := by rfl
def t_p15_11_81_15 : CertTree := (B 0x5a 14 (P 0x5c4e) (B 0 72 (P 0x5c) (B 0x54 24 (P 0x5c59) (B 0 17 (B 0x605f5c58575251 42 (P 0x6f) (P 0x6b)) (P 0x6f5f5c5b58575251)))))
theorem ct_p15_11_81_15 : checkOneKTree (15) (107) 11 81 0x321860a0c14892102c800 0x200000000000000000800 0x20090c125860a4c908960224024 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_81_15 = true := by rfl
def hp1Cert_p15_11_81 : List CertTree := [t_p15_11_81_0,t_p15_11_81_1,t_p15_11_81_2,t_p15_11_81_3,t_p15_11_81_4,t_p15_11_81_5,t_p15_11_81_6,t_p15_11_81_7,t_p15_11_81_8,t_p15_11_81_9,t_p15_11_81_10,t_p15_11_81_11,t_p15_11_81_12,t_p15_11_81_13,t_p15_11_81_14,t_p15_11_81_15]

theorem checkHp1_p15_11_81 : checkKAll (15) (107) 11 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 81)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_81 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 81)) = 0x321860a0c14892102c800 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) = 0x200000000000000000800 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (15))))) = 0x20090c125860a4c908960224024 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_11_81
  refine checkKAll_of_dirs (cs1 := [t_p15_11_81_9,t_p15_11_81_10,t_p15_11_81_11,t_p15_11_81_12,t_p15_11_81_13,t_p15_11_81_14,t_p15_11_81_15]) (aBits := [14,15,17,24,29,32,35,39,42,44]) (bBits := [50,51,57,59,65,66,71,72,77,80]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_11_81_0 ?_; refine checkKDirList_cons_tree ct_p15_11_81_1 ?_; refine checkKDirList_cons_tree ct_p15_11_81_2 ?_; refine checkKDirList_cons_tree ct_p15_11_81_3 ?_; refine checkKDirList_cons_tree ct_p15_11_81_4 ?_; refine checkKDirList_cons_tree ct_p15_11_81_5 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_11_81_6 ?_; refine checkKDirList_cons_tree ct_p15_11_81_7 ?_; refine checkKDirList_cons_tree ct_p15_11_81_8 ?_; rfl
  · refine checkKDirList_cons_tree ct_p15_11_81_9 ?_; refine checkKDirList_cons_tree ct_p15_11_81_10 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_11_81_11 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_11_81_12 ?_; refine checkKDirList_cons_tree ct_p15_11_81_13 ?_; refine checkKDirList_cons_tree ct_p15_11_81_14 ?_; refine checkKDirList_cons_tree ct_p15_11_81_15 ?_; rfl

def t_p15_11_92_0 : CertTree := (B 0x4e443228 15 (B 0x56555351504d4123 39 (P 0x7d) (P 0x68)) (B 0 66 (P 0x63b1aea6695a57463f3c2a) (B 0x3c 24 (P 0x746e655f59565351504a46422c) (B 0 42 (P 0x99776b5f5c535046423e) D))))
theorem ct_p15_11_92_0 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_0 = true := by rfl
def t_p15_11_92_1 : CertTree := (B 0x5a565351 72 (B 0x6c 35 (P 0x64) (P 0x78)) (P 0x60))
theorem ct_p15_11_92_1 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_1 = true := by rfl
def t_p15_11_92_2 : CertTree := (B 0x433c30 24 (P 0x605956535251502c) (B 0x32 42 (P 0x94776b535251503e) D))
theorem ct_p15_11_92_2 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_2 = true := by rfl
def t_p15_11_92_3 : CertTree := (P 0x5a59)
theorem ct_p15_11_92_3 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_3 = true := by rfl
def t_p15_11_92_4 : CertTree := (B 0x5f565350 42 (P 0x5c) D)
theorem ct_p15_11_92_4 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_4 = true := by rfl
def t_p15_11_92_5 : CertTree := (B 0x605f57524b44433d3c 42 (P 0x3e) D)
theorem ct_p15_11_92_5 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_5 = true := by rfl
def t_p15_11_92_6 : CertTree := (P 0x64)
theorem ct_p15_11_92_6 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_6 = true := by rfl
def t_p15_11_92_7 : CertTree := (P 0x544c4b433d3c)
theorem ct_p15_11_92_7 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_92_7 = true := by rfl
def t_p15_11_92_8 : CertTree := (B 0x736e67605f5a5856534c4b4946443d3c 42 (P 0x3e) D)
theorem ct_p15_11_92_8 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_92_8 = true := by rfl
def t_p15_11_92_9 : CertTree := (B 0x605f524b44433d3c 42 (P 0x3e) D)
theorem ct_p15_11_92_9 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_92_9 = true := by rfl
def t_p15_11_92_10 : CertTree := (B 0x6c605f5d4e4443423d 42 (P 0x3e) D)
theorem ct_p15_11_92_10 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_92_10 = true := by rfl
def t_p15_11_92_11 : CertTree := (B 0x443d3c3a322e 50 (P 0x70645f5a585553504c4b37) (B 0x625346 72 (P 0x6b5d5851504c3f33) (B 0x4b33 32 (P 0x675f575249) (B 0x5f52b867 35 (B 0x8e785a58 39 (P 0x603b) (B 0x70643b 24 (P 0x2c) (B 0 42 (P 0x3e) D))) (P 0x37)))))
theorem ct_p15_11_92_11 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_92_11 = true := by rfl
def t_p15_11_92_12 : CertTree := (B 0x574544433d36322e 29 (P 0x31) (B 0x3c 72 (P 0x33) (B 0x5d 39 (P 0x7e7d5f59543b) (B 0x7e7554503b 24 (P 0x2c) (B 0x655f56 42 (P 0x3e) D)))))
theorem ct_p15_11_92_12 : checkOneKTree (15) (118) 11 92 0x100321860a0c14892102c800 0x100000000000000000000800 0x10420180c325860a4c908960224024 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_92_12 = true := by rfl
def hp1Cert_p15_11_92 : List CertTree := [t_p15_11_92_0,t_p15_11_92_1,t_p15_11_92_2,t_p15_11_92_3,t_p15_11_92_4,t_p15_11_92_5,t_p15_11_92_6,t_p15_11_92_7,t_p15_11_92_8,t_p15_11_92_9,t_p15_11_92_10,t_p15_11_92_11,t_p15_11_92_12]

theorem checkHp1_p15_11_92 : checkKAll (15) (118) 11 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 92)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_92 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 92)) = 0x100321860a0c14892102c800 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) = 0x100000000000000000000800 := by rfl
  have hRem : (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (15))))) = 0x10420180c325860a4c908960224024 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_11_92
  refine checkKAll_of_dirs (cs1 := [t_p15_11_92_8,t_p15_11_92_9,t_p15_11_92_10,t_p15_11_92_11,t_p15_11_92_12]) (aBits := [14,15,17,24,29,32,35,39,42,44,50,51]) (bBits := [57,59,65,66,71,72,77,80,81]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_11_92_0 ?_; refine checkKDirList_cons_tree ct_p15_11_92_1 ?_; refine checkKDirList_cons_tree ct_p15_11_92_2 ?_; refine checkKDirList_cons_tree ct_p15_11_92_3 ?_; refine checkKDirList_cons_tree ct_p15_11_92_4 ?_; refine checkKDirList_cons_tree ct_p15_11_92_5 ?_; refine checkKDirList_cons_tree ct_p15_11_92_6 ?_; refine checkKDirList_cons_tree ct_p15_11_92_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_11_92_8 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_11_92_9 ?_; refine checkKDirList_cons_tree ct_p15_11_92_10 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_11_92_11 ?_; refine checkKDirList_cons_tree ct_p15_11_92_12 ?_; rfl

def t_p15_11_95_0 : CertTree := (B 0x4e2f2b28 15 (B 0x5d5c555351504d4a20 42 (P 0x7e) (P 0x68)) (B 0x41 66 (P 0x7d69665a55504d39cb573f3c2a) (B 0x3c 42 (P 0x9c99776b555150c64d453e) (B 0 24 (B 0x5f5956555351504d29 51 (P 0x786e) (P 0xa76e)) D))))
theorem ct_p15_11_95_0 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_0 = true := by rfl
def t_p15_11_95_1 : CertTree := (B 0xbb4d4742 24 (P 0xafab5d5c5a5951) (B 0xb84a 17 (P 0xb2a95c525143) (B 0x51 35 (P 0x785d5a5552) (B 0 50 (P 0x7a6e) (B 0 57 (P 0x63605d5c56) (B 0 59 (P 0x95917b77504c) (B 0 71 (P 0x615d5a5552) (B 0 39 (P 0x7d65555352) (B 0 42 (P 0x7ea09c775c56) (B 0xb5b1685c 14 (P 0x56535244) (B 0x56 29 (B 0x6c5d 81 (B 0x4b 32 (P 0x52) (B 0 51 (P 0x69) (B 0 65 (P 0x5b) (B 0 72 D (B 0 77 (K 0) (P 0x4f)))))) (P 0x7e4b)) (P 0x6c625d))))))))))))
theorem ct_p15_11_95_1 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_1 = true := by rfl
def t_p15_11_95_2 : CertTree := (B 0x52514d434241 24 (B 0xac5953504a44 51 (P 0x78) (P 0x6e)) (B 0x50 42 (B 0x775c56 81 (B 0x996f5a57 14 (P 0x4e4c) (B 0x4c46 29 (P 0x5d) (B 0 35 D (B 0 39 (P 0x59) (B 0 44 (P 0x5e) (B 0 50 (B 0 51 D (B 0 59 (P 0x7b) (B 0 71 D (B 0 72 D (B 0 77 (P 0x4f) (X 0 LeafCert.inExtraK0)))))) (P 0x64))))))) (P 0x9c996b4b)) D))
theorem ct_p15_11_95_2 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_2 = true := by rfl
def t_p15_11_95_3 : CertTree := (P 0x5a5955)
theorem ct_p15_11_95_3 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_3 = true := by rfl
def t_p15_11_95_4 : CertTree := (B 0x534d4b494342413c 42 (P 0x47) D)
theorem ct_p15_11_95_4 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_4 = true := by rfl
def t_p15_11_95_5 : CertTree := (B 0x52514d4b434241 42 (P 0x615c565047) D)
theorem ct_p15_11_95_5 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_5 = true := by rfl
def t_p15_11_95_6 : CertTree := (B 0x5a51424138 42 (P 0x3e) D)
theorem ct_p15_11_95_6 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_6 = true := by rfl
def t_p15_11_95_7 : CertTree := (B 0x59 42 (B 0x6cc57b776f6862514d4b47423e 59 (P 0x403d) (P 0x5c)) D)
theorem ct_p15_11_95_7 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_95_7 = true := by rfl
def t_p15_11_95_8 : CertTree := (B 0x413c 42 (P 0x56473e3b) D)
theorem ct_p15_11_95_8 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_95_8 = true := by rfl
def t_p15_11_95_9 : CertTree := (B 0x69665a4b41 14 (P 0x3f) (P 0xaba28d7d6e605350))
theorem ct_p15_11_95_9 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_95_9 = true := by rfl
def t_p15_11_95_10 : CertTree := (B 0x51424138 42 (P 0x3e) D)
theorem ct_p15_11_95_10 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_95_10 = true := by rfl
def t_p15_11_95_11 : CertTree := (B 0x4e4d42413f 42 (B 0xca7b6c5d3e 14 (P 0x36) (P 0x3b)) D)
theorem ct_p15_11_95_11 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_95_11 = true := by rfl
def t_p15_11_95_12 : CertTree := (B 0x62534d4b4342413c 42 (P 0x47) D)
theorem ct_p15_11_95_12 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_95_12 = true := by rfl
def t_p15_11_95_13 : CertTree := (B 0x41392f 42 (B 0xca574d47453e 14 (P 0x4e4c2d) (P 0x5c5a51504c3b)) D)
theorem ct_p15_11_95_13 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_95_13 = true := by rfl
def t_p15_11_95_14 : CertTree := (B 0x2f2b28 15 (B 0xb15d5553514d4a20 72 (P 0x7b) (P 0x60)) (B 0x41 24 (B 0x5f5956555351504d4b29 17 (P 0x604c) (P 0x5a4c)) (B 0 42 (B 0xc64d3e 17 (B 0x774230 66 (P 0x696652504f4b3c39) (B 0x533c39 39 (B 0x7d685f 81 (P 0x54524f4b2a) (B 0x6f5746 51 (P 0x62524f4b) (B 0x756e624b 44 (P 0x4f) (P 0x72706b)))) (P 0x686552514f4b38))) (P 0x9c996b555251504f4b22)) D)))
theorem ct_p15_11_95_14 : checkOneKTree (15) (121) 11 95 0x900321860a0c14892102c800 0x800000000000000000000800 0xb00a0110c325860a4c908960224024 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_95_14 = true := by rfl
def hp1Cert_p15_11_95 : List CertTree := [t_p15_11_95_0,t_p15_11_95_1,t_p15_11_95_2,t_p15_11_95_3,t_p15_11_95_4,t_p15_11_95_5,t_p15_11_95_6,t_p15_11_95_7,t_p15_11_95_8,t_p15_11_95_9,t_p15_11_95_10,t_p15_11_95_11,t_p15_11_95_12,t_p15_11_95_13,t_p15_11_95_14]

theorem checkHp1_p15_11_95 : checkKAll (15) (121) 11 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 95)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_95 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 95)) = 0x900321860a0c14892102c800 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) = 0x800000000000000000000800 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (15))))) = 0xb00a0110c325860a4c908960224024 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_11_95
  refine checkKAll_of_dirs (cs1 := [t_p15_11_95_8,t_p15_11_95_9,t_p15_11_95_10,t_p15_11_95_11,t_p15_11_95_12,t_p15_11_95_13,t_p15_11_95_14]) (aBits := [14,15,17,24,29,32,35,39,42,44,50,51]) (bBits := [57,59,65,66,71,72,77,80,81,92]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_11_95_0 ?_; refine checkKDirList_cons_tree ct_p15_11_95_1 ?_; refine checkKDirList_cons_tree ct_p15_11_95_2 ?_; refine checkKDirList_cons_tree ct_p15_11_95_3 ?_; refine checkKDirList_cons_tree ct_p15_11_95_4 ?_; refine checkKDirList_cons_tree ct_p15_11_95_5 ?_; refine checkKDirList_cons_tree ct_p15_11_95_6 ?_; refine checkKDirList_cons_tree ct_p15_11_95_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_11_95_8 ?_; refine checkKDirList_cons_tree ct_p15_11_95_9 ?_; refine checkKDirList_cons_tree ct_p15_11_95_10 ?_; refine checkKDirList_cons_tree ct_p15_11_95_11 ?_; refine checkKDirList_cons_tree ct_p15_11_95_12 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_11_95_13 ?_; refine checkKDirList_cons_tree ct_p15_11_95_14 ?_; rfl

def t_p15_11_102_0 : CertTree := (B 0x4e45423f3c 17 (P 0x5d5a5452514f4b48) (B 0x43 32 (P 0x5d5a52514f4b) (B 0 35 (P 0x5d5a52514f4b) (B 0 81 (P 0x5b5a52514f4b) (B 0x6c4b 51 (P 0xa17566) (B 0 66 (P 0x63605a5746) (B 0 15 (B 0xbb5a52514a3b37 95 (P 0x5d53b84d) (P 0x685d4d49)) (B 0x4637 57 (P 0x928d77605d51) (B 0 80 (P 0x62b8a5a4696058) (B 0 95 (P 0x6b5d5a535251504d3a) (B 0 50 (P 0x675ab8a47a6960) (B 0x5a 92 (P 0x76b85d53504c3d) (B 0x3d 77 (P 0xa6625d4c49) (B 0xb85d4c 24 (P 0x5352514f40) (B 0 39 (P 0x5e52514f) (B 0xafac764f 65 (P 0x6a) (P 0x67)))))))))))))))))
theorem ct_p15_11_102_0 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_0 = true := by rfl
def t_p15_11_102_1 : CertTree := (B 0x5d514e4b4a3b 95 (P 0x49) (B 0x4d 92 (P 0x6eb55650) (P 0x6852504c)))
theorem ct_p15_11_102_1 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_1 = true := by rfl
def t_p15_11_102_2 : CertTree := (P 0x5a5452514f4e)
theorem ct_p15_11_102_2 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_2 = true := by rfl
def t_p15_11_102_3 : CertTree := (B 0x6c544e4543423c 35 (P 0x40) (B 0x5d4b 57 (P 0x605146) (B 0x55 39 (P 0x4f46) (B 0 50 (P 0x907d7a69605a) (B 0 81 (P 0x69604f4c) (B 0x5a4f 72 (P 0x787267605251) (B 0x46 32 (P 0x3d) (B 0 59 (P 0x777263) (B 0x72 51 (P 0x746f66) (B 0 42 (P 0xa071) (B 0 71 (P 0x6f6852) (B 0x6f6152 65 (P 0x4d) (P 0x71)))))))))))))
theorem ct_p15_11_102_3 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_3 = true := by rfl
def t_p15_11_102_4 : CertTree := (P 0x5452514e4b4543423f)
theorem ct_p15_11_102_4 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_4 = true := by rfl
def t_p15_11_102_5 : CertTree := (B 0x554e 77 (P 0x74656462) (B 0x5a4c 59 (P 0x78775e54) (P 0x63)))
theorem ct_p15_11_102_5 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_5 = true := by rfl
def t_p15_11_102_6 : CertTree := (P 0x6f686561)
theorem ct_p15_11_102_6 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_6 = true := by rfl
def t_p15_11_102_7 : CertTree := (P 0x5d54514b)
theorem ct_p15_11_102_7 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 44 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_11_102_7 = true := by rfl
def t_p15_11_102_8 : CertTree := (P 0x5a57544e)
theorem ct_p15_11_102_8 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_8 = true := by rfl
def t_p15_11_102_9 : CertTree := (P 0x927e6865)
theorem ct_p15_11_102_9 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_9 = true := by rfl
def t_p15_11_102_10 : CertTree := (B 0xad5d5a55514e 65 (P 0x4d) (B 0x7b78 32 (P 0x60) (B 0 44 (P 0x49) (B 0 50 (P 0x4f) (B 0 51 (P 0x50) (B 0 59 (P 0x53) (B 0 66 (P 0x4c) (B 0 42 (B 0 71 (P 0x7e64) (P 0x47)) (B 0 71 (P 0x47) (P 0x6564))))))))))
theorem ct_p15_11_102_10 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_10 = true := by rfl
def t_p15_11_102_11 : CertTree := (P 0x8c7d6562554e)
theorem ct_p15_11_102_11 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_11 = true := by rfl
def t_p15_11_102_12 : CertTree := (P 0x5d5c58554e)
theorem ct_p15_11_102_12 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_12 = true := by rfl
def t_p15_11_102_13 : CertTree := (P 0x69605d52514e4c4b4543423f)
theorem ct_p15_11_102_13 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_13 = true := by rfl
def t_p15_11_102_14 : CertTree := (B 0x53504e4643423f 39 (P 0x685f5956) (P 0x937d))
theorem ct_p15_11_102_14 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_14 = true := by rfl
def t_p15_11_102_15 : CertTree := (P 0x5d535251504e4d4b413f3c)
theorem ct_p15_11_102_15 : checkOneKTree (15) (128) 11 102 0x40900321860a0c14892102c800 0x40000000000000000000000800 0xa0190c325860a4c908960200000 95 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_11_102_15 = true := by rfl
def hp1Cert_p15_11_102 : List CertTree := [t_p15_11_102_0,t_p15_11_102_1,t_p15_11_102_2,t_p15_11_102_3,t_p15_11_102_4,t_p15_11_102_5,t_p15_11_102_6,t_p15_11_102_7,t_p15_11_102_8,t_p15_11_102_9,t_p15_11_102_10,t_p15_11_102_11,t_p15_11_102_12,t_p15_11_102_13,t_p15_11_102_14,t_p15_11_102_15]

theorem checkHp1_p15_11_102 : checkKAll (15) (128) 11 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 102)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_11_102 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 11 102)) = 0x40900321860a0c14892102c800 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) = 0x40000000000000000000000800 := by rfl
  have hRem : (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (15))))) = 0xa0190c325860a4c908960200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_11_102
  refine checkKAll_of_dirs (cs1 := [t_p15_11_102_8,t_p15_11_102_9,t_p15_11_102_10,t_p15_11_102_11,t_p15_11_102_12,t_p15_11_102_13,t_p15_11_102_14,t_p15_11_102_15]) (aBits := [14,15,17,24,29,32,35,39,42,44,50,51]) (bBits := [57,59,65,66,71,72,77,80,81,92,95]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_11_102_0 ?_; refine checkKDirList_cons_tree ct_p15_11_102_1 ?_; refine checkKDirList_cons_tree ct_p15_11_102_2 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_11_102_3 ?_; refine checkKDirList_cons_tree ct_p15_11_102_4 ?_; refine checkKDirList_cons_tree ct_p15_11_102_5 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_11_102_6 ?_; refine checkKDirList_cons_tree ct_p15_11_102_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_11_102_8 ?_; refine checkKDirList_cons_tree ct_p15_11_102_9 ?_; refine checkKDirList_cons_tree ct_p15_11_102_10 ?_; refine checkKDirList_cons_tree ct_p15_11_102_11 ?_; refine checkKDirList_cons_tree ct_p15_11_102_12 ?_; refine checkKDirList_cons_tree ct_p15_11_102_13 ?_; refine checkKDirList_cons_tree ct_p15_11_102_14 ?_; refine checkKDirList_cons_tree ct_p15_11_102_15 ?_; rfl

def hp0Cert_p15_11 : List (List CertTree) := [hp1Cert_p15_11_15,hp1Cert_p15_11_17,hp1Cert_p15_11_24,hp1Cert_p15_11_29,hp1Cert_p15_11_32,hp1Cert_p15_11_35,hp1Cert_p15_11_39,hp1Cert_p15_11_42,hp1Cert_p15_11_44,hp1Cert_p15_11_50,hp1Cert_p15_11_51,hp1Cert_p15_11_57,hp1Cert_p15_11_59,hp1Cert_p15_11_65,hp1Cert_p15_11_66,hp1Cert_p15_11_71,hp1Cert_p15_11_72,hp1Cert_p15_11_77,hp1Cert_p15_11_80,hp1Cert_p15_11_81,hp1Cert_p15_11_92,hp1Cert_p15_11_95,hp1Cert_p15_11_102]

theorem checkHp0_p15_11 : checkHp0Cert (15) 0x40900321860a0c14892102c804 11 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [14,15,17,24,29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_11 = true := by
  unfold hp0Cert_p15_11
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_11_102 ?_
  rfl

def hp1Cert_p15_14_15 : List CertTree :=
[]

theorem checkHp1_p15_14_15 : checkKAll (15) (44) 14 15 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 15)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_15 = true := by rfl

def hp1Cert_p15_14_17 : List CertTree :=
[]

theorem checkHp1_p15_14_17 : checkKAll (15) (46) 14 17 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 17)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 17)) (peelOutside (46) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 17)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_17 = true := by rfl

def hp1Cert_p15_14_24 : List CertTree :=
[(P 0x65),(P 0x706c6a67)]

theorem checkHp1_p15_14_24 : checkKAll (15) (53) 14 24 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 24)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 24)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_24 = true := by rfl

def hp1Cert_p15_14_32 : List CertTree :=
[(P 0x6564)]

theorem checkHp1_p15_14_32 : checkKAll (15) (61) 14 32 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 32)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 32)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_32 = true := by rfl

def hp1Cert_p15_14_35 : List CertTree :=
[]

theorem checkHp1_p15_14_35 : checkKAll (15) (64) 14 35 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 35)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_35 = true := by rfl

def hp1Cert_p15_14_39 : List CertTree :=
[(P 0x6556)]

theorem checkHp1_p15_14_39 : checkKAll (15) (68) 14 39 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 39)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 39)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_39 = true := by rfl

def hp1Cert_p15_14_42 : List CertTree :=
[(P 0x56),(P 0x78726f6d6a69),(P 0x73726f6e6d),(P 0x73726f6e6d),(B 0x78766f69676460 17 (P 0x5e) (P 0x777563)),(P 0x7d726f6d6a69)]

theorem checkHp1_p15_14_42 : checkKAll (15) (71) 14 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 42)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_42 = true := by rfl

def hp1Cert_p15_14_44 : List CertTree :=
[(P 0x9a978f7f7e736f6b626055),(P 0x76706f6b6762605e5d)]

theorem checkHp1_p15_14_44 : checkKAll (15) (73) 14 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 44)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_44 = true := by rfl

def hp1Cert_p15_14_50 : List CertTree :=
[(B 0x7a786e61605c5b4e 44 (P 0x7c7b7673675d58) (B 0x73524f 39 (P 0x625d57) (B 0x6d6a675d57 24 (P 0x56) (B 0 42 (P 0x54) D)))),(P 0x68676361605c5b58),(B 0x7a786e5c5852 42 (P 0x5a5451) (B 0x706d6b60 24 (P 0x5653) D))]

theorem checkHp1_p15_14_50 : checkKAll (15) (79) 14 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 50)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_50 = true := by rfl

def hp1Cert_p15_14_51 : List CertTree :=
[(P 0x726f6a69),(P 0x746e),(P 0x6f),(P 0x756a69),(B 0x80786f6966 15 (P 0x746b) (B 0 24 (P 0x746a) (B 0x6a 32 (B 0 35 D (B 0 39 D (X 0 LeafCert.inExtraK0))) (P 0x72)))),(B 0x6d6b 35 (P 0x70) (P 0x7570))]

theorem checkHp1_p15_14_51 : checkKAll (15) (80) 14 51 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 51)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_51 = true := by rfl

def hp1Cert_p15_14_57 : List CertTree :=
[(P 0x6547),(P 0x6c),(P 0x6c59555451),(P 0x6f6e6c69605b5a555451),(B 0x7a786f5551 24 (P 0x59564f) D)]

theorem checkHp1_p15_14_57 : checkKAll (15) (86) 14 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 57)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 57)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_57 = true := by rfl

def hp1Cert_p15_14_59 : List CertTree :=
[(B 0x776f4f4e4645 35 (P 0x5b55534c49) (B 0x6a61605855 50 (P 0x917d7b7a7873524c) (B 0x67534c49 42 (P 0x51) (P 0x645c)))),(P 0x6c6763605d5c59585554),(P 0x6b65),(B 0x7a78584f4e 39 (P 0x635e5d595453) (B 0x8b806f6d675e5d54 24 (P 0x59) (B 0x74 32 (P 0x7c736a) (P 0x6a61))))]

theorem checkHp1_p15_14_59 : checkKAll (15) (88) 14 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 59)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_59 = true := by rfl

def hp1Cert_p15_14_65 : List CertTree :=
[(B 0x4e4d4c3f 57 (P 0x42) (B 0x7a6f45 59 (P 0x7367615d524340) (B 0x735e5d494340 24 (P 0x44) (B 0x6663 42 (P 0x51) D)))),(B 0xa676736e665f5d524e4d 35 (P 0x7c75746461) (P 0x7f9694786461)),(P 0x6a696463605f5e5d5b5852),(P 0x6564),(P 0x766463605f5e5d5b5852),(P 0x6b64),(B 0x5d4e4d494543 32 (P 0x7371705f5b5654524c) (B 0x5b52 57 (P 0x5142) (P 0x7670a9a5a27a73)))]

theorem checkHp1_p15_14_65 : checkKAll (15) (94) 14 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 65)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 65)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_65 = true := by rfl

def hp1Cert_p15_14_66 : List CertTree :=
[(P 0x65),(B 0x5251 15 (P 0x68) (P 0x67)),(P 0x6f696360),(P 0x6866),(P 0x786f6c696663605b5a57),(P 0x69)]

theorem checkHp1_p15_14_66 : checkKAll (15) (95) 14 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 66)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_66 = true := by rfl

def hp1Cert_p15_14_71 : List CertTree :=
[(B 0x594e4847463f 51 (P 0xa27a78605d51) (B 0x60 24 (P 0x41) (B 0 42 (B 0x7b776854 35 (P 0x4f) (P 0x74)) D))),(B 0x787666635d594e 42 (P 0x7b6853) D),(B 0x786361605e5d5b594e 39 (P 0x6550) (P 0x7c979174)),(P 0x57),(P 0x6d63605d59),(P 0x7f7876736361605e5d5b594e),(P 0x907a78),(P 0x6d654f4e4746),(B 0x7a594e473f 39 (P 0x6b65645d5b5650) (B 0x6b5d50 42 (P 0x6968645b555445) (B 0x7e68 24 (P 0x565541) D)))]

theorem checkHp1_p15_14_71 : checkKAll (15) (100) 14 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 71)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_71 = true := by rfl

def hp1Cert_p15_14_72 : List CertTree :=
[(P 0x645638),(B 0xb26f6c5d585754524b 15 (P 0x65614a) (B 0 42 (P 0x9d9c6860) (B 0 24 (B 0x50 59 (P 0x7774) (P 0x9074)) D))),(P 0x4a49464542),(P 0x7c756f6c666361605d),(P 0x958f7c736aa0787563605d5851),(P 0x5751),(P 0x5a5851),(B 0x907a78635d5851 42 (P 0x77757269) (P 0xa6968d807c757269)),(P 0x6c63605d),(B 0x514642 32 (B 0 24 (P 0x76756f6c6967665f5d5940) (B 0x6c40 39 (P 0x6f69615d5857) (B 0x5d 50 (P 0x64b5a57e7a786e675b) (B 0x7a4c 59 (P 0x8b857e7d77706d5c58) (B 0x7e94774f 15 (P 0x7b756f65595655) (P 0x917c75736f55)))))) (B 0x9e6c6966605d5855544f48 39 (P 0x70685f) (B 0x7e 50 (P 0x705c) (P 0x7a70)))),(B 0x59474645 17 (P 0x5739) (B 0x3a 24 (P 0x5f5e5d40) (B 0 42 (P 0x716c686463605d53) D)))]

theorem checkHp1_p15_14_72 : checkKAll (15) (101) 14 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 72)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_72 = true := by rfl

def hp1Cert_p15_14_77 : List CertTree :=
[(B 0x625f 65 (P 0x73) (P 0x67)),(B 0x655f5d595654504f4e4a4645 57 (P 0x4b) (P 0x6c60)),(B 0x5e5d 42 (P 0x7b776362) D),(B 0x7d706361544f4e 42 (P 0x696253) D),(P 0x63),(P 0x5a54),(B 0x7566 32 (B 0x74 50 (P 0x61) (B 0 42 (X 0 LeafCert.inExtraK0) D)) (P 0x9674)),(B 0x675e5d 42 (P 0x7b6362) D),(B 0xa667625f5d 42 (P 0x6f6b) D),(B 0x59544e4a4746453f 24 (P 0x504f41) (B 0 42 (B 0xb29e7b7768625553 32 (P 0x725e) (P 0x695e)) D)),(B 0x6c6362605d58 71 D (P 0x6e5f55))]

theorem checkHp1_p15_14_77 : checkKAll (15) (106) 14 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 77)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_77 = true := by rfl

def hp1Cert_p15_14_80 : List CertTree :=
[(B 0x605d 72 (P 0x6c) (P 0x63)),(B 0x4e3f3e3a 39 (P 0x6e67625c5b5244) (B 0x6257 57 (P 0xab776f6b5c474536) (B 0x45 66 (P 0x665c5b5250c54239) (B 0x6f39 24 (P 0x9e655f5c5b5235) (B 0x665f 42 (P 0xb0807b7771685a47) D))))),(P 0x60),(B 0x5d5c5b5554504e 42 (P 0x56) D),(B 0x7d78615d4e45 42 (P 0x6a5655545147) D),(P 0x514e),(B 0x5d554e45 42 (P 0x56545147) D),(B 0x594e45433f3e3a36 51 (P 0x6964605d5752504948) (B 0x6b5c50 39 (P 0x656453524944) (B 0x54 24 (P 0x564435) (B 0 42 (P 0x68645f56524947) D)))),(B 0x6c5d5c 17 (P 0x656057) (P 0x6b62605b58)),(B 0x625c585031 24 (P 0x9d6e655f56) (B 0x5f 42 (B 0xa6776b 32 (P 0x5e) (P 0x7667)) D))]

theorem checkHp1_p15_14_80 : checkKAll (15) (109) 14 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 80)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_80 = true := by rfl

def hp1Cert_p15_14_81 : List CertTree :=
[(P 0x56),(B 0x9e665a5754524e4c4b 15 (P 0x67625c) (B 0x55 57 (P 0x6f6c604f) (B 0x6f 35 (P 0xa3757269) (B 0 51 (P 0x6e5d5b) (B 0x75 77 (P 0x58) (B 0x5b 71 (P 0x6b61) (B 0x61 65 (P 0x64) (P 0x67)))))))),(B 0x57504f4e48463a39 15 (P 0x5f) (P 0x604140)),(B 0x4f4e 50 (B 0x6042 15 (P 0x4140) (B 0x6f4c40 59 D (B 0x8e7a61 24 (P 0x56555346) (B 0x7f7866 39 (P 0x46) (P 0x6d9c75))))) (P 0x51)),(B 0xa6635d4f4e48 39 (P 0x5f574c) (B 0x78755746 42 (P 0x6249) (B 0x69615449 15 D (P 0x7055)))),(P 0x67625f5d5b5a574f4e48),(P 0x75716862605b5a574f4e),(P 0x524f4e),(P 0x514f4e),(P 0x524f4e),(P 0x60),(P 0x4d4840),(B 0x4f4e483a39 32 (B 0x663f 50 (B 0x7a60423d 39 (P 0x5750) (P 0x756d5046)) (P 0x51)) (P 0x68665d3f)),(B 0x6c63605d5a5754 32 (P 0x6f67666158) (P 0x6f696158)),(B 0x645c5a 17 (P 0x679f6357) (P 0x6b616057))]

theorem checkHp1_p15_14_81 : checkKAll (15) (110) 14 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 81)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_81 = true := by rfl

def t_p15_14_92_0 : CertTree := (B 0x5856555453 71 D (P 0x65))
theorem ct_p15_14_92_0 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_92_0 = true := by rfl
def t_p15_14_92_1 : CertTree := (B 0x4e3f302825 39 (P 0x65625f5652503832) (B 0 81 (B 0xab635b5a575452502a 24 (P 0x53) (P 0x5f)) (B 0x57 80 (B 0xb2625b5552502e2b 72 (P 0x5e5d) (B 0x60 44 D (B 0x67 59 D (P 0x76)))) (B 0x46322b 57 (P 0x6f6c6058555250423b36) (B 0x45 66 (P 0xb2a19e6966585552503c39) (B 0x6f39 42 (P 0x9c8066585552513b) (B 0x503b 24 (B 0xb2585655535229 59 (P 0x63) (P 0x9374)) D)))))))
theorem ct_p15_14_92_1 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_92_1 = true := by rfl
def t_p15_14_92_2 : CertTree := (B 0x5956504f4e4a4541403f3b3736 81 (P 0x6058575433) (B 0x54 66 (P 0x66656342) (B 0x63 42 (P 0x605844) (B 0x65 57 (P 0x604b) (B 0x6c 59 (P 0x60) (P 0xa474))))))
theorem ct_p15_14_92_2 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_92_2 = true := by rfl
def t_p15_14_92_3 : CertTree := (B 0x5f564f4e 42 (B 0x7753 72 (P 0x4b) (B 0x9e8f7b 51 (B 0x7a716b 35 D (B 0 39 D (B 0 44 (P 0x5e) (B 0 50 (P 0x52) (B 0 59 (P 0x58) (B 0 65 (B 0 71 D (X 0 LeafCert.inExtraK0)) (P 0x52))))))) (P 0x5c))) D)
theorem ct_p15_14_92_3 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_92_3 = true := by rfl
def t_p15_14_92_4 : CertTree := (B 0x4e3f 42 (P 0x6965615e5b5a54534f4544403e) D)
theorem ct_p15_14_92_4 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_92_4 = true := by rfl
def t_p15_14_92_5 : CertTree := (B 0x5f5d594e49413f 42 (P 0x533e) D)
theorem ct_p15_14_92_5 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_92_5 = true := by rfl
def t_p15_14_92_6 : CertTree := (P 0x988f89807b776f63625a54534e453f3e)
theorem ct_p15_14_92_6 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_92_6 = true := by rfl
def t_p15_14_92_7 : CertTree := (B 0x735f56504e3f 42 (P 0x3e) D)
theorem ct_p15_14_92_7 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 65 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_92_7 = true := by rfl
def t_p15_14_92_8 : CertTree := (B 0x594e3f 42 (P 0x69685e54534f44403e) D)
theorem ct_p15_14_92_8 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_92_8 = true := by rfl
def t_p15_14_92_9 : CertTree := (B 0x45 42 (P 0x5c583e) D)
theorem ct_p15_14_92_9 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_92_9 = true := by rfl
def t_p15_14_92_10 : CertTree := (B 0x5f4e3f32 42 (P 0x7b776b5c5853504f3e) D)
theorem ct_p15_14_92_10 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_92_10 = true := by rfl
def t_p15_14_92_11 : CertTree := (B 0x4e4844393332 42 (P 0x5f5a58573e) D)
theorem ct_p15_14_92_11 : checkOneKTree (15) (121) 14 92 0x100321860a0c14892102c000 0x100000000000000000004000 0xb0420180c325860a4c908944220824 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_92_11 = true := by rfl
def hp1Cert_p15_14_92 : List CertTree := [t_p15_14_92_0,t_p15_14_92_1,t_p15_14_92_2,t_p15_14_92_3,t_p15_14_92_4,t_p15_14_92_5,t_p15_14_92_6,t_p15_14_92_7,t_p15_14_92_8,t_p15_14_92_9,t_p15_14_92_10,t_p15_14_92_11]

theorem checkHp1_p15_14_92 : checkKAll (15) (121) 14 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 92)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_92 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 92)) = 0x100321860a0c14892102c000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) = 0x100000000000000000004000 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 92)) (15))))) = 0xb0420180c325860a4c908944220824 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_14_92
  refine checkKAll_of_dirs (cs1 := [t_p15_14_92_7,t_p15_14_92_8,t_p15_14_92_9,t_p15_14_92_10,t_p15_14_92_11]) (aBits := [15,17,24,29,32,35,39,42,44,50,51]) (bBits := [57,59,65,66,71,72,77,80,81]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_14_92_0 ?_; refine checkKDirList_cons_tree ct_p15_14_92_1 ?_; refine checkKDirList_cons_tree ct_p15_14_92_2 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_14_92_3 ?_; refine checkKDirList_cons_tree ct_p15_14_92_4 ?_; refine checkKDirList_cons_tree ct_p15_14_92_5 ?_; refine checkKDirList_cons_tree ct_p15_14_92_6 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_14_92_7 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_14_92_8 ?_; refine checkKDirList_cons_tree ct_p15_14_92_9 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_14_92_10 ?_; refine checkKDirList_cons_tree ct_p15_14_92_11 ?_; rfl

def t_p15_14_95_0 : CertTree := (B 0x605d5c55544e 72 (P 0x7b) (P 0x63))
theorem ct_p15_14_95_0 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_95_0 = true := by rfl
def t_p15_14_95_1 : CertTree := (B 0x4e48413f3a39302f2b25 57 (P 0x6f6c605c55524f4d45) (B 0x4d 42 (P 0x9c7b775c55524f3e) (B 0 24 (B 0xb55f5c555352504f29 59 (P 0x9077) (P 0xa474)) D)))
theorem ct_p15_14_95_1 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_95_1 = true := by rfl
def t_p15_14_95_2 : CertTree := (B 0x5f5c55 72 (B 0x5d 59 (P 0x77) (P 0x74)) (P 0x605d))
theorem ct_p15_14_95_2 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_95_2 = true := by rfl
def t_p15_14_95_3 : CertTree := (B 0x5c53524e4d4c4645413f 42 (P 0x47) D)
theorem ct_p15_14_95_3 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_95_3 = true := by rfl
def t_p15_14_95_4 : CertTree := (B 0x4e4d41403f3a 42 (B 0x4745 17 (B 0x775449463b39 39 (P 0x6c6865625f) (P 0x38)) (P 0x565554503b)) D)
theorem ct_p15_14_95_4 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_95_4 = true := by rfl
def t_p15_14_95_5 : CertTree := (B 0x5d594e4d463f3a 42 (B 0x6f6862544745 17 (B 0x71615f584f4940 44 D (B 0 50 (B 0 51 D (B 0 59 (B 0 66 D (X 0 LeafCert.inExtraK0)) (P 0x43))) (P 0x65))) (P 0x3b)) D)
theorem ct_p15_14_95_5 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_95_5 = true := by rfl
def t_p15_14_95_6 : CertTree := (B 0x6c5d514d464542413a 17 (P 0x39) (P 0x594940))
theorem ct_p15_14_95_6 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_95_6 = true := by rfl
def t_p15_14_95_7 : CertTree := (B 0x534e4d4c4645413f 42 (P 0x47) D)
theorem ct_p15_14_95_7 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_95_7 = true := by rfl
def t_p15_14_95_8 : CertTree := (B 0x4e4d48413a392f 17 (P 0x5c5a575530) (B 0x5340 42 (P 0x5c5a57553b) D))
theorem ct_p15_14_95_8 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_95_8 = true := by rfl
def t_p15_14_95_9 : CertTree := (B 0x4e413a2f2b25 66 (P 0x7a786966554f4d3c2d) (B 0 24 (B 0xb55f5c595655504f4d29 72 (B 0x5d 50 (P 0x70) (P 0x80)) (P 0x605d)) (B 0x53 42 (B 0x775c554f4d3e 39 (P 0x65625f) (P 0x676562)) D)))
theorem ct_p15_14_95_9 : checkOneKTree (15) (124) 14 95 0x900321860a0c14892102c000 0x800000000000000000004000 0xb00a0110c325860a4c908944220820 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_95_9 = true := by rfl
def hp1Cert_p15_14_95 : List CertTree := [t_p15_14_95_0,t_p15_14_95_1,t_p15_14_95_2,t_p15_14_95_3,t_p15_14_95_4,t_p15_14_95_5,t_p15_14_95_6,t_p15_14_95_7,t_p15_14_95_8,t_p15_14_95_9]

theorem checkHp1_p15_14_95 : checkKAll (15) (124) 14 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 95)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_95 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 95)) = 0x900321860a0c14892102c000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) = 0x800000000000000000004000 := by rfl
  have hRem : (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 95)) (15))))) = 0xb00a0110c325860a4c908944220820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_14_95
  refine checkKAll_of_dirs (cs1 := [t_p15_14_95_6,t_p15_14_95_7,t_p15_14_95_8,t_p15_14_95_9]) (aBits := [15,17,24,29,32,35,39,42,44,50,51]) (bBits := [57,59,65,66,71,72,77,80,81,92]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_14_95_0 ?_; refine checkKDirList_cons_tree ct_p15_14_95_1 ?_; refine checkKDirList_cons_tree ct_p15_14_95_2 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_14_95_3 ?_; refine checkKDirList_cons_tree ct_p15_14_95_4 ?_; refine checkKDirList_cons_tree ct_p15_14_95_5 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_14_95_6 ?_; refine checkKDirList_cons_tree ct_p15_14_95_7 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_14_95_8 ?_; refine checkKDirList_cons_tree ct_p15_14_95_9 ?_; rfl

def t_p15_14_102_0 : CertTree := (B 0x5d544e4a49474138 95 (P 0x55504c) (B 0x554d 17 (P 0x5048) (B 0 32 (P 0x5a57) (B 0 35 (P 0x50) (B 0 81 (P 0x50) (B 0x5a 80 (P 0x5b) (B 0x5c 71 (P 0x7e) (P 0x65))))))))
theorem ct_p15_14_102_0 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_0 = true := by rfl
def t_p15_14_102_1 : CertTree := (B 0x52514f4e48452e2d 42 (P 0x9b7b70) (B 0 44 (P 0x605d57544c) (B 0 72 (P 0x605d57544c) (B 0x605d 80 (P 0x6746) (B 0x55 57 (P 0x6f) (B 0 59 (P 0x6c) (B 0 39 (P 0x80) (B 0 77 (P 0x6e58) (B 0x58 50 (P 0x76) (B 0 66 (P 0x7366) (B 0x9e66 92 (B 0x4c 24 (B 0 35 (P 0x5b) (B 0 51 (P 0x6b) (B 0 65 D (B 0 71 (P 0x61) (B 0 81 (P 0x54) (B 0 95 (K 0) (P 0x46))))))) (P 0x53)) (P 0x6a4c))))))))))))
theorem ct_p15_14_102_1 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 17 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_1 = true := by rfl
def t_p15_14_102_2 : CertTree := (P 0xa165595653504f4e4c4a46454241403a)
theorem ct_p15_14_102_2 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_2 = true := by rfl
def t_p15_14_102_3 : CertTree := (B 0xc1574e4845 80 (P 0x50433e) (B 0 24 (B 0x6f5655534f46 42 (P 0x74716562) (P 0x49)) (B 0 71 (B 0xb56f66595547 50 D (B 0 66 D (B 0x51 72 (B 0x63 44 D (P 0x4b)) (P 0x5d)))) (B 0x66 42 (P 0x696556554c44) (B 0x49 39 (B 0x756f68 77 (P 0x7e7c6d554c46) (P 0x5f554c4641)) (B 0 77 (B 0x7e7c6d5f5e554f4c41 57 (P 0x71) (P 0x6c)) (B 0 57 (B 0x77 59 (P 0x6c655a585546) (P 0xa98c76716c655a5553)) (B 0 59 (P 0xb2a98c77766c655a5553) (B 0x5a55 44 (B 0x3f 72 (P 0x745d46) (P 0x625d584b)) (B 0 72 (P 0x625d584b3f) (B 0x6051c26a5d5846 35 (B 0 66 (P 0x3d) (P 0x7d6f4c)) (B 0 81 (P 0x3d) (B 0x72 50 (B 0 66 (P 0x805e4c) (P 0x5c4c)) (B 0 66 (P 0x5c4c) (P 0x6e5e4c)))))))))))))))
theorem ct_p15_14_102_3 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 32 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_3 = true := by rfl
def t_p15_14_102_4 : CertTree := (B 0x4f4e45 66 (P 0x7063615a5451) (B 0x7d 71 (P 0x9c787069686661) (B 0x9e7861 24 (P 0xa2756956534c46) (B 0x5e4c 42 (P 0xac7b71706949) (B 0xad706949 39 (P 0x6e5f) (B 0 77 (P 0x7e74) (B 0x46 44 D (B 0 51 (P 0x7a) (B 0 59 (B 0 57 (B 0 80 (K 0) (P 0x55)) (P 0x6c)) (P 0x7f))))))))))
theorem ct_p15_14_102_4 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 35 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_4 = true := by rfl
def t_p15_14_102_5 : CertTree := (P 0x7c74aca47e7d76756e625f4f4e)
theorem ct_p15_14_102_5 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 39 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_5 = true := by rfl
def t_p15_14_102_6 : CertTree := (B 0x774e 71 (P 0x66594c) (B 0x6556554c 39 D (B 0x80716b62 24 (P 0x53) (P 0x988f7b))))
theorem ct_p15_14_102_6 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 42 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_6 = true := by rfl
def t_p15_14_102_7 : CertTree := (B 0x5d4e49 39 (P 0x6d5f4f) (B 0x67a97b62 57 (P 0x61) (P 0x706463)))
theorem ct_p15_14_102_7 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 44 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_7 = true := by rfl
def t_p15_14_102_8 : CertTree := (P 0x5c5a514e)
theorem ct_p15_14_102_8 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 50 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_8 = true := by rfl
private abbrev v_p15_14_102_9 := verifyTree (15) (131) 14 102 43 false (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) 
def t_p15_14_102_9 : CertTree := (P 0x6c)
theorem ct_p15_14_102_9 : v_p15_14_102_9 26 0x40000000000200000000004000 0x4010022006020c008801004000 0x832006004c100000000000 0x832006004c100000000000 [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000008000000000000,0),(0x200000004000000000000,0),(0x8000000000100000000000,0)] t_p15_14_102_9 = true := by rfl
theorem ct_p15_14_102_9_k : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 57 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_14_102_9 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000200000000004000) (Pc2 := 0x4010022006020c008801004000) (r2 := 0x4a0190c32486084c908944200000) (m2 := 0) (c2 := []) (r3 := 0x832006004c100000000000) (m3 := 0x832006004c100000000000) (c3 := [(0x60000000000000000,0),(0x20000040000000000000,0),(0x100000008000000000000,0),(0x200000004000000000000,0),(0x8000000000100000000000,0)]) rfl rfl rfl ct_p15_14_102_9
def t_p15_14_102_10 : CertTree := (P 0x5c5a514e)
theorem ct_p15_14_102_10 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 66 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_10 = true := by rfl
def t_p15_14_102_11 : CertTree := (P 0x66594e)
theorem ct_p15_14_102_11 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 71 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_11 = true := by rfl
def t_p15_14_102_12 : CertTree := (B 0x5d4e49 39 (P 0x6d5f4f) (B 0x67a97b62 59 (P 0x61) (P 0x706463)))
theorem ct_p15_14_102_12 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 72 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_12 = true := by rfl
def t_p15_14_102_13 : CertTree := (B 0x655f4f4e 42 (P 0x9695907b777649) (P 0x7c76756e49))
theorem ct_p15_14_102_13 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 77 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_13 = true := by rfl
def t_p15_14_102_14 : CertTree := (B 0x504e 24 (P 0x564f) (B 0x625f 42 (P 0x52) (B 0x6b 71 (P 0x6f) (B 0x55 35 D (B 0 39 (P 0x65) (B 0 77 (P 0x5d584f) (B 0x4f 44 (P 0x5d) (B 0 72 (P 0x54) (P 0x5d54)))))))))
theorem ct_p15_14_102_14 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 80 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_14 = true := by rfl
def t_p15_14_102_15 : CertTree := (B 0x7569615a574f4e45 80 (P 0x6b) (P 0x55))
theorem ct_p15_14_102_15 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 81 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_15 = true := by rfl
def t_p15_14_102_16 : CertTree := (B 0x564e45403a 57 (P 0x93806b5fbfbbb8b1a17b7753) (B 0 39 (B 0x8d7d6e62bbb25f5950 42 (P 0x53) (B 0x7e 32 (P 0x493f) (P 0x635d3f))) (B 0x504f46 80 (P 0x7d6e605f58534c42) (B 0x5f 59 (P 0x6e6d5eb8b5ae6c58) (B 0x58 66 (P 0xb8aea19b80746b) (B 0 50 (P 0xa07d766d635a) (B 0x7d 44 (P 0x7b746d5d55) (B 0x55 42 (P 0x6b696553) (B 0x53 72 (P 0x634b) (P 0x6ea17b5d))))))))))
theorem ct_p15_14_102_16 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_16 = true := by rfl
def t_p15_14_102_17 : CertTree := (B 0xac5c4e4d 32 (P 0x575451) (B 0x60 39 (P 0x65625f53) (B 0 42 (P 0xa49f9c774c) (B 0 77 (P 0xa9a07d766253) (B 0x62 35 (P 0x5b4f4c) (B 0 81 (P 0x544f4c) (B 0x5a 44 (P 0x5d5350) (B 0 72 (P 0x5d5350) (B 0xb55d 65 D (B 0 51 (P 0x726e64) (B 0x6764 24 (P 0x50) (B 0 57 (B 0 59 (B 0 50 (B 0 66 (P 0x63) (B 0 71 (P 0x5e) (B 0 92 (P 0x49) (K 0)))) (P 0x6a)) (P 0x6c)) (P 0x71)))))))))))))
theorem ct_p15_14_102_17 : checkOneKTree (15) (131) 14 102 0x40900321860a0c14892102c000 0x40000000000000000000004000 0x4a0190c325860a4c908944200000 95 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_14_102_17 = true := by rfl
def hp1Cert_p15_14_102 : List CertTree := [t_p15_14_102_0,t_p15_14_102_1,t_p15_14_102_2,t_p15_14_102_3,t_p15_14_102_4,t_p15_14_102_5,t_p15_14_102_6,t_p15_14_102_7,t_p15_14_102_8,t_p15_14_102_9,t_p15_14_102_10,t_p15_14_102_11,t_p15_14_102_12,t_p15_14_102_13,t_p15_14_102_14,t_p15_14_102_15,t_p15_14_102_16,t_p15_14_102_17]

theorem checkHp1_p15_14_102 : checkKAll (15) (131) 14 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 102)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_14_102 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 14 102)) = 0x40900321860a0c14892102c000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) = 0x40000000000000000000004000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 102)) (15))))) = 0x4a0190c325860a4c908944200000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_14_102
  refine checkKAll_of_dirs (cs1 := [t_p15_14_102_10,t_p15_14_102_11,t_p15_14_102_12,t_p15_14_102_13,t_p15_14_102_14,t_p15_14_102_15,t_p15_14_102_16,t_p15_14_102_17]) (aBits := [15,17,24,29,32,35,39,42,44,50,51,57]) (bBits := [59,65,66,71,72,77,80,81,92,95]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p15_14_102_0 ?_; refine checkKDirList_cons_tree ct_p15_14_102_1 ?_; refine checkKDirList_cons_tree ct_p15_14_102_2 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p15_14_102_3 ?_; refine checkKDirList_cons_tree ct_p15_14_102_4 ?_; refine checkKDirList_cons_tree ct_p15_14_102_5 ?_; refine checkKDirList_cons_tree ct_p15_14_102_6 ?_; refine checkKDirList_cons_tree ct_p15_14_102_7 ?_; refine checkKDirList_cons_tree ct_p15_14_102_8 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_14_102_9_k ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_14_102_10 ?_; refine checkKDirList_cons_tree ct_p15_14_102_11 ?_; refine checkKDirList_cons_tree ct_p15_14_102_12 ?_; refine checkKDirList_cons_tree ct_p15_14_102_13 ?_; refine checkKDirList_cons_tree ct_p15_14_102_14 ?_; refine checkKDirList_cons_tree ct_p15_14_102_15 ?_; refine checkKDirList_cons_tree ct_p15_14_102_16 ?_; refine checkKDirList_cons_tree ct_p15_14_102_17 ?_; rfl

def hp0Cert_p15_14 : List (List CertTree) := [hp1Cert_p15_14_15,hp1Cert_p15_14_17,hp1Cert_p15_14_24,hp1Cert_p15_14_32,hp1Cert_p15_14_35,hp1Cert_p15_14_39,hp1Cert_p15_14_42,hp1Cert_p15_14_44,hp1Cert_p15_14_50,hp1Cert_p15_14_51,hp1Cert_p15_14_57,hp1Cert_p15_14_59,hp1Cert_p15_14_65,hp1Cert_p15_14_66,hp1Cert_p15_14_71,hp1Cert_p15_14_72,hp1Cert_p15_14_77,hp1Cert_p15_14_80,hp1Cert_p15_14_81,hp1Cert_p15_14_92,hp1Cert_p15_14_95,hp1Cert_p15_14_102]

theorem checkHp0_p15_14 : checkHp0Cert (15) 0x40900321860a0c14892102c804 14 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [15,17,24,29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_14 = true := by
  unfold hp0Cert_p15_14
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_24 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_14_102 ?_
  rfl

def hp1Cert_p15_15_17 : List CertTree :=
[]

theorem checkHp1_p15_15_17 : checkKAll (15) (47) 15 17 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 17)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_17 = true := by rfl

def hp1Cert_p15_15_29 : List CertTree :=
[]

theorem checkHp1_p15_15_29 : checkKAll (15) (59) 15 29 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 29)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_29 = true := by rfl

def hp1Cert_p15_15_32 : List CertTree :=
[(P 0x928f7b787473706e6564)]

theorem checkHp1_p15_15_32 : checkKAll (15) (62) 15 32 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 32)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_32 = true := by rfl

def hp1Cert_p15_15_35 : List CertTree :=
[(P 0x7b7776706b68),(P 0x7a787573706e6b)]

theorem checkHp1_p15_15_35 : checkKAll (15) (65) 15 35 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 35)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_35 = true := by rfl

def hp1Cert_p15_15_42 : List CertTree :=
[(P 0x78706f6c)]

theorem checkHp1_p15_15_42 : checkKAll (15) (72) 15 42 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 42)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (peelOutside (72) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_42 = true := by rfl

def hp1Cert_p15_15_44 : List CertTree :=
[(P 0x72706d686362615e),(P 0x6f605e),(P 0x7e7a7874706d6862615e)]

theorem checkHp1_p15_15_44 : checkKAll (15) (74) 15 44 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 44)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_44 = true := by rfl

def hp1Cert_p15_15_50 : List CertTree :=
[(P 0x60),(P 0x807b77746d6b68656461),(P 0x71706f),(P 0x726f6b68),(P 0x77706f6c6b6968),(P 0x77706e68)]

theorem checkHp1_p15_15_50 : checkKAll (15) (80) 15 50 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 50)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_50 = true := by rfl

def hp1Cert_p15_15_57 : List CertTree :=
[(P 0x7170686564),(P 0x786b686461605d)]

theorem checkHp1_p15_15_57 : checkKAll (15) (87) 15 57 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (87) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_57 = true := by rfl

def hp1Cert_p15_15_59 : List CertTree :=
[(P 0x8c807d7b7a7774716b6865565553504f4c4a),(P 0xa0807d746b6865645e5b52504f4c4a)]

theorem checkHp1_p15_15_59 : checkKAll (15) (89) 15 59 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 59)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_59 = true := by rfl

def hp1Cert_p15_15_65 : List CertTree :=
[(P 0x5150),(P 0x7774716e6b68655e5c5856555250),(P 0x716f6c6a5f5c),(B 0x6e665f 29 (P 0x6c6a) (P 0x6f)),(P 0x6e69),(P 0x686760),(P 0x6b6a68),(P 0x63625f),(P 0x695f5c),(P 0x77746c68645f5d5c58),(P 0x6e686564615f)]

theorem checkHp1_p15_15_65 : checkKAll (15) (95) 15 65 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 65)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_65 = true := by rfl

def hp1Cert_p15_15_66 : List CertTree :=
[(P 0x6966)]

theorem checkHp1_p15_15_66 : checkKAll (15) (96) 15 66 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_66 = true := by rfl

def hp1Cert_p15_15_71 : List CertTree :=
[(B 0x7e7d7a716e6b68655c56504d4a494746 50 (P 0x5a58ac78) (P 0x78777455)),(P 0x716f6563615e5956),(P 0x5756),(P 0x6f6a6462615e5d5c595655),(P 0x6d6a6462615e5d595655),(B 0x7d7a787368655e5c594d 29 (P 0x746d615552) (P 0x6d635a55)),(P 0x716f6563615e5956),(B 0x7a77716b68655956534a4746 39 (P 0x92867e7d7574) (P 0x58524f)),(B 0x68655c594d4a4746 32 (P 0x605148) (B 0 35 (P 0x78777574716e6b55) (B 0 51 (P 0x757473716e6b6455) (B 0x786b64 24 (P 0x7d7a676640) (P 0x746e694c40))))),(P 0x514f)]

theorem checkHp1_p15_15_71 : checkKAll (15) (101) 15 71 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 71)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_71 = true := by rfl

def hp1Cert_p15_15_72 : List CertTree :=
[(P 0x716c6360585655),(P 0x676560),(P 0x64),(P 0x69605d),(B 0x605d5c585551504e 44 (P 0x6254) (P 0x7b63)),(B 0x5d59514e4b4a 65 D (B 0x68564d 17 (P 0x48) (P 0x7e60)))]

theorem checkHp1_p15_15_72 : checkKAll (15) (102) 15 72 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 72)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (peelOutside (102) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_72 = true := by rfl

def hp1Cert_p15_15_77 : List CertTree :=
[(P 0x7a5ebbb5b27e75746e6b6865625f5c56504d4a47413d38),(P 0x716c68625f5e5d565450),(P 0x6968615f5a5856),(P 0x7d7675746f6d6b68655f5c5956504d4c47),(P 0x6964615f51504d4c),(P 0x65625f),(P 0x6964615f51504d4c),(P 0x68676160),(P 0x6b68615f5a5856),(B 0x7a777468625f5653504c4741 39 (P 0x7d6c6b67655e554f) (B 0xa9807e5e46 51 (P 0x605b) (P 0x6b65))),(B 0x7a5f504d43413d 59 (P 0x77716e6b686562534f4c40) (B 0x534c40 39 (P 0x957d787574716d6b68655c59) (B 0x58bb7d74 42 (P 0x6765645c) (B 0x80685c 32 (P 0x5752) (P 0x766e52))))),(P 0x575650),(B 0x6b6865625f5c56534d4c474641 65 (P 0x868074ac93787771) (P 0x6e645243)),(B 0x605d514b49 71 D (B 0x585047 44 (P 0x7e7b636254) (B 0x5fab7b62 35 (P 0x5a55) (P 0x7a6355))))]

theorem checkHp1_p15_15_77 : checkKAll (15) (107) 15 77 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 77)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_77 = true := by rfl

def hp1Cert_p15_15_80 : List CertTree :=
[(P 0x60),(B 0x927d7774716e6b6865625f5c56504f4d4a4641403e3b3a 32 (P 0x3f) (P 0x665e)),(P 0x625f),(P 0x7a7775746b6562605e5c5856504f4d4a),(P 0xada6a496957b777671685f5c56504d4a),(P 0x5a5851504d),(P 0x7d9e8f8d807a7199967c7765625f5c56504a),(P 0x625f),(B 0x6b6865625f5c56504d4a403e3b3a 32 (P 0x574846433f) (B 0 51 (P 0x7877747166) (B 0xbebbb866 39 (P 0x675e58) (P 0x716f6d5e4f)))),(P 0x605f5d5c5b),(B 0x625f5c5653504d4c3d 71 (P 0x6b615b52) (B 0x6855 59 (P 0x655b) (B 0x716e5b 24 (P 0x745e) (P 0x4f))))]

theorem checkHp1_p15_15_80 : checkKAll (15) (110) 15 80 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 80)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_80 = true := by rfl

def hp1Cert_p15_15_81 : List CertTree :=
[(P 0x6f625f5c5b5a57565554)]

theorem checkHp1_p15_15_81 : checkKAll (15) (111) 15 81 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_81 = true := by rfl

def hp1Cert_p15_15_92 : List CertTree :=
[(P 0x5c),(B 0x6e68655f5c595653504d4a47413832 29 (P 0x453c30) (B 0 32 (P 0x5148463f33) (B 0 66 (P 0x5a5149483d3c) (B 0 81 (P 0x4b392d) (B 0 80 (B 0x8984807b7a7774716b623a 71 (P 0x37) (P 0x40)) (B 0x3a2e 35 (P 0x7d7b7876746b55) (B 0 51 (P 0x7774736b6657) (B 0 71 (B 0x7dcac17e746b66 50 (P 0x55) (P 0x7255)) (P 0x7bc4c1bbac746b66))))))))),(P 0x64),(B 0x7d6e68655f5c56504d4a474140 59 (P 0x5e4f4c43) (B 0x774f 44 (P 0x4b3f) (P 0x8783805e))),(B 0x6f6e6b68655c565553504d4a4947444140 44 D (P 0x8680)),(P 0x6e6b6858575653504f4d4a47),(P 0x6556555350),(B 0x776e6b68655c565553504d4a49444140 51 D (P 0x605b52)),(B 0x6b68655f5c5653504d4a47444038 39 (B 0x756e3a 35 (P 0x70665d514c) (P 0x9a927a7776)) (P 0x7d6e3a)),(B 0x6e625f5c5653504d4a44414032 71 (P 0x7b7a7877716b6865) (B 0x6537 59 (P 0x7a7877716b6843) (B 0x7143 29 (P 0x4e30) (B 0 66 (P 0x5a483d3c) (B 0x55 42 (P 0x7e776c6b493d) (B 0x3d 32 (P 0x3f33) (B 0 44 (P 0x5d4b3f) (B 0 35 (B 0 57 (P 0x4236) (P 0x7b73584c)) (P 0x997b7a70)))))))))]

theorem checkHp1_p15_15_92 : checkKAll (15) (122) 15 92 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 92)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 92)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 92)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_92 = true := by rfl

def hp1Cert_p15_15_95 : List CertTree :=
[(P 0x51),(B 0x625c595653504d4c4a474641 77 (B 0x6e58 42 (P 0x6852) (B 0x68 32 (P 0x5e48) (P 0x7675))) (P 0x68655f49)),(P 0x5d5b5650),(P 0x61),(P 0x706964615a56),(P 0x625e5c565350),(P 0x5c),(P 0x625e5c565350),(B 0x625653504d4c 72 (P 0x5d584e) (B 0x58 42 (P 0x52) (B 0x5c 29 (P 0x5e) (B 0 35 (P 0x554b) (B 0 39 (P 0x685f) (B 0 71 (P 0x4f) (B 0x76684f 50 (P 0x64) (B 0x6e 44 (P 0x7b) (B 0 51 (P 0x5e) (P 0x7f)))))))))),(B 0x5b5650 32 (P 0x52) (P 0x7e6f61)),(B 0x625c534d4c4a474644413d 39 (P 0x9a7d6e5f56504940) (B 0 51 (P 0xa666655650) (B 0 57 (P 0x77686050) (B 0 50 (P 0xb1ab9d907a6958) (B 0 66 (P 0x7e7057) (B 0 44 (P 0x807e745d) (B 0 59 (P 0x9e77655650) (B 0 24 (P 0x74716d56b15f594940) (B 0xb2775f564940 29 (P 0x9a6c) (B 0 81 (P 0x695b) (P 0x675b)))))))))))]

theorem checkHp1_p15_15_95 : checkKAll (15) (125) 15 95 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 95)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 95)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 95)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_95 = true := by rfl

def t_p15_15_102_0 : CertTree := (P 0x5856)
theorem ct_p15_15_102_0 : checkOneKTree (15) (132) 15 102 0x40900321860a0c148921028000 0x40000000000000000000008000 0x325860a48000000000000 24 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_15_102_0 = true := by rfl
def t_p15_15_102_1 : CertTree := (P 0x56)
theorem ct_p15_15_102_1 : checkOneKTree (15) (132) 15 102 0x40900321860a0c148921028000 0x40000000000000000000008000 0x325860a48000000000000 29 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) false t_p15_15_102_1 = true := by rfl
def t_p15_15_102_2 : CertTree := (P 0x6e5f56)
theorem ct_p15_15_102_2 : checkOneKTree (15) (132) 15 102 0x40900321860a0c148921028000 0x40000000000000000000008000 0x325860a48000000000000 92 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_15_102_2 = true := by rfl
def t_p15_15_102_3 : CertTree := (P 0xa4625c4e)
theorem ct_p15_15_102_3 : checkOneKTree (15) (132) 15 102 0x40900321860a0c148921028000 0x40000000000000000000008000 0x325860a48000000000000 95 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) true t_p15_15_102_3 = true := by rfl
def hp1Cert_p15_15_102 : List CertTree := [t_p15_15_102_0,t_p15_15_102_1,t_p15_15_102_2,t_p15_15_102_3]

theorem checkHp1_p15_15_102 : checkKAll (15) (132) 15 102 (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 102)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (peelOutside (132) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (15))))) (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) hp1Cert_p15_15_102 = true := by
  have hPc : (Nat.land 0x40900321860a0c14892102c804 (rangeMask 15 102)) = 0x40900321860a0c148921028000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) = 0x40000000000000000000008000 := by rfl
  have hRem : (peelOutside (132) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 102)) (15))))) = 0x325860a48000000000000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p15_15_102
  refine checkKAll_of_dirs (cs1 := [t_p15_15_102_2,t_p15_15_102_3]) (aBits := [17,24,29,32,35,39,42,44,50,51,57]) (bBits := [59,65,66,71,72,77,80,81,92,95]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_15_102_0 ?_; refine checkKDirList_cons_tree ct_p15_15_102_1 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p15_15_102_2 ?_; refine checkKDirList_cons_tree ct_p15_15_102_3 ?_; rfl

def hp0Cert_p15_15 : List (List CertTree) := [hp1Cert_p15_15_17,hp1Cert_p15_15_29,hp1Cert_p15_15_32,hp1Cert_p15_15_35,hp1Cert_p15_15_42,hp1Cert_p15_15_44,hp1Cert_p15_15_50,hp1Cert_p15_15_57,hp1Cert_p15_15_59,hp1Cert_p15_15_65,hp1Cert_p15_15_66,hp1Cert_p15_15_71,hp1Cert_p15_15_72,hp1Cert_p15_15_77,hp1Cert_p15_15_80,hp1Cert_p15_15_81,hp1Cert_p15_15_92,hp1Cert_p15_15_95,hp1Cert_p15_15_102]

theorem checkHp0_p15_15 : checkHp0Cert (15) 0x40900321860a0c14892102c804 15 (inExtraK0 (15)) (inExtra (15)) (inLoss (15)) [17,24,29,32,35,39,42,44,50,51,57,59,65,66,71,72,77,80,81,92,95,102] hp0Cert_p15_15 = true := by
  unfold hp0Cert_p15_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_17 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_35 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_50 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p15_15_102 ?_
  rfl

end Gk04
