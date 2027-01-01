import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m45_47_84 : List CertTree :=
[(B 0x4239 59 (P 0x61514e4b) (B 0x3f 80 (P 0x494637) (B 0x615c 71 (B 0x605d504b 66 (P 0x4645) (B 0x4845 74 (P 0x4e) (B 0x52 77 (X 0x3a LeafCert.inExtraK0) (X 0x3a LeafCert.inExtraK0)))) (P 0x705f5e5d4b43)))),(B 0x615c514e4946453f3a39 71 (P 0x37) (P 0x4342)),(P 0x46),(P 0x514b4948474342),(B 0x594d49443a39 59 (P 0x6054) (P 0x51)),(B 0x837d5f57564a413933 59 D (B 0x4f493f 66 (P 0x4645) (B 0x45 71 (P 0x4b40) (B 0x40 74 (P 0x3d) (K 0))))),(B 0x7e59563e393330 66 (P 0x5c3c) (P 0x5753))]

theorem checkHp1_m45_47_84 : checkKAll (-45) (86) 47 84 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 84)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 84)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 84)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_84 = true := by rfl

def hp1Cert_m45_47_95 : List CertTree :=
[(P 0x815956503f393833302f)]

theorem checkHp1_m45_47_95 : checkKAll (-45) (97) 47 95 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 95)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 95)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 95)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_95 = true := by rfl

def hp1Cert_m45_47_96 : List CertTree :=
[(B 0x3936312e2d2b2a 84 (B 0x595648 71 (P 0x5d834b434033) (B 0x403c 59 (P 0x76735e423a37) (B 0x45423f3a3730 66 D (P 0x58)))) D),(B 0x62545339 59 (P 0x5c5857514f4846) D),(P 0x885d59524b464340),(B 0x85715644 59 (P 0x4e3f) D),(P 0x4a39),(B 0x3e39 59 (B 0x5f5936 71 (P 0x4b4342) (P 0x4b464342)) D),(B 0x3f3c3937 71 (P 0x52514b4643) (P 0x5b5385807a525142)),(B 0x4139332f2e2b2a27 66 (P 0x7e78755653443e38) (B 0x5c5338 84 (B 0x91895956504a 59 (P 0x3736) (P 0x3736)) D))]

theorem checkHp1_m45_47_96 : checkKAll (-45) (98) 47 96 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 96)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 96)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 96)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_96 = true := by rfl

def hp1Cert_m45_47_99 : List CertTree :=
[(B 0x39312e2b2a 59 (P 0x403f3c37363330) (B 0x30 74 (P 0x3f34) (B 0x915d 66 (P 0x4b7f7661725b574d48) (B 0 80 (P 0x474637) (B 0x615437 71 (B 0x5a4b403c 77 (B 0x423a 84 (X 0x33 LeafCert.inExtraK0) (X 0x33 LeafCert.inExtraK0)) (B 0x52423a 84 (X 0x33 LeafCert.inExtraK0) (X 0x33 LeafCert.inExtraK0))) (P 0x55524f48403c)))))),(B 0x5d4e3f302b 71 (P 0x433733) (B 0x4233 84 (P 0x5956535043) (P 0x43))),(P 0x4130),(B 0x7a60857e7559585148423a 50 D (P 0x5e5a5239)),(B 0x615d58544d484442403f3d3a36 50 D (B 0 66 (P 0x47) (K 0))),(B 0x5f4a48413a 66 (P 0x4d4939) (B 0x5753 71 (P 0x6d605e494037) (B 0x58494033 74 (P 0x3f) (B 0x5d4f 50 (P 0x3d) (X 0 (LeafCert.neither [35,14] [(5,[(-64,-1)])] [35,14] [[(5,1),(35,1),(44,1),(57,1),(74,1),(96,1)],[(5,-1),(14,1),(57,-1),(65,1),(66,1),(74,-1),(87,1),(96,-1)]] 0x1000004000200100800000020 1 [(-64,-3)])))))),(B 0x5c50484730 50 D (P 0x8983626145)),(B 0x5956302b 74 (P 0x524d8f8b5d4e44403f34) (B 0x5034 50 (P 0x73615b48433d) (B 0x36 77 (B 0x7c5f3a3931 71 (P 0x4b483c) (B 0x67605140 66 (P 0x4d) (B 0 80 (P 0x37) (X 0 (LeafCert.inExtraNotLoss 0x8001060008100800004000 1 [(-70,1)]))))) (B 0x7d7c573a39 71 (P 0x8985746d60) (B 0x6760585140 66 D (B 0 80 D (K 0))))))),(B 0x38302f28252421 66 (P 0x32) (B 0x5f6e5c4d41 80 (P 0x3c2e) (P 0x7a746253462e))),(B 0x312e2a 59 (P 0x5c574e484542403f3d3c36343330) (B 0x3430 95 (P 0x38372f28) (B 0x2b 71 (P 0x4b4847433c) (B 0x8c3c 74 (P 0x4442403f) (B 0x40 84 (P 0x7674615f525043) (B 0x765f3633 77 (P 0x42) (P 0x5e5a585251)))))))]

theorem checkHp1_m45_47_99 : checkKAll (-45) (101) 47 99 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 99)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 99)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_99 = true := by rfl

def hp1Cert_m45_47_102 : List CertTree :=
[(B 0x3a36 71 (P 0x605d4b403d) (B 0x4b 74 (P 0x4e403d) (B 0x4e 59 (P 0x735c3f3d) (B 0x3f3d 84 (P 0x5e554543) (P 0x5a895845))))),(B 0x31 74 (P 0x54514e) (B 0x403f 66 (P 0x4f4d37) (B 0 71 (P 0x4b4682755d59) (B 0 50 (P 0x61605e5c57483c39) (B 0x765c7d61603933 77 D (B 0 84 (P 0x36) (B 0x51 80 (K 0x453a) (K 0x453a)))))))),(P 0x574d),(B 0x60554e464540 50 (P 0x42) (K 0)),(B 0x7c5f54504746 50 D (B 0 71 (P 0x3c) (B 0 77 D (B 0 74 (K 0x403f) (K 0x403f))))),(B 0x56 80 (P 0x54) (B 0x3a 50 (P 0x49464539) (B 0x39 66 (P 0x484637) (P 0x494846)))),(B 0x4139383433312e2d 66 (P 0x4d48403e) (B 0x4d 84 (P 0x5f504836) (B 0x625036 80 D (B 0x3a 71 (P 0x3c) (B 0 77 D (B 0 59 (B 0x30 74 D (K 0x3f)) (B 0x30 74 (K 0x403f) (K 0x403f)))))))),(B 0 95 (B 0x5c4139383433312e2d2b 80 D (B 0x3a 71 (P 0x4b3c) (B 0x3c 84 (P 0x5f50) (B 0x50 66 D (B 0 77 D (B 0 59 (B 0x30 74 D (K 0x3f)) (B 0x30 74 (K 0x403f) (K 0x403f)))))))) (B 0x312e2b 66 (P 0x8e8c5c5a4d4744) (B 0 50 (B 0x37342d 71 (P 0x433c3a) (B 0x8c3c 80 (P 0x4b43) (B 0x705a433a 59 (P 0x613330) (B 0x3330 74 D (P 0x5b45))))) (B 0x393734332d 71 (P 0x8b855d59524b433c) (B 0x3c 77 (P 0x4e4b453d) (B 0 84 (P 0x617c715a585742) (B 0 80 (B 0x7c5f5a504b 59 (B 0x30 74 D (K 0x3f)) (B 0x30 74 (K 0x403f) (K 0x403f))) (B 0x615a4b493a 59 (B 0x30 74 D (K 0x3f)) (B 0x30 74 (K 0x403f) (K 0x403f)))))))))),(B 0x5d4236 95 (P 0x413d) (B 0x403d3a 66 (P 0x5a46) (B 0x46 84 (P 0x6e5848) (B 0x5848 59 (P 0x3f) (P 0x5e)))))]

theorem checkHp1_m45_47_102 : checkKAll (-45) (104) 47 102 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 102)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 102)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_102 = true := by rfl

def hp1Cert_m45_47_110 : List CertTree :=
[(B 0x4d34322b2a292220 66 (P 0x574744413e38) (B 0x44413e 84 (P 0x504a48) (B 0x53 71 (P 0x434031) (B 0 59 (P 0x615e3d3a) (B 0x3731 74 (P 0x4640) (B 0x975e5b40 77 D (P 0x58))))))),(B 0x29252420 84 (B 0x97845956534e4a3f35 71 (P 0x433d34) (P 0x504d4842)) D),(P 0x5857424140),(B 0x5d5c44433e39333229 84 (P 0x2a) D),(P 0x3533),(B 0x5c4d393329252420 84 (P 0x3f3a372a) D),(B 0x564d443c393332312e 84 (P 0x36) D),(B 0x3029252420 66 (P 0x23) (B 0x3e32 96 (P 0x3c) (B 0x755f5c4d 71 (B 0x5a3328 84 (P 0x2a) (B 0x514842 80 (P 0x3c) (B 0x6255 59 (P 0x4e1c) (B 0x1c 74 D (B 0x2b 95 (P 0x401f) (B 0x1f 77 (X 0x2e LeafCert.inExtraK0) (X 0x2e LeafCert.inExtraK0))))))) (P 0x5a584642373328)))),(B 0x32312e2d2925 66 (P 0x725a41403e342f) (B 0x3e 71 (P 0x43414034) (B 0x34 95 (P 0x534d41403d) (B 0x2b 99 (P 0x5b4d42403d3627) (B 0x33 84 (P 0x7d775c535041) (B 0x605341 77 D (B 0 80 D (B 0x3d 96 (B 0x392a 59 (B 0x28 74 D (K 0x37)) (B 0x28 74 (K 0x4037) (K 0x4037))) (B 0x392a 59 (B 0x28 74 D (K 0x37)) (B 0x28 74 (K 0x4037) (K 0x4037)))))))))))]

theorem checkHp1_m45_47_110 : checkKAll (-45) (112) 47 110 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 110)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 110)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_110 = true := by rfl

def hp1Cert_m45_47_116 : List CertTree :=
[(B 0x3b2c221b1a 102 (P 0x4d4b473d34332d2a24231e) (B 0x4b2d 99 (P 0x36343330242321) (B 0 84 (B 0x944a42a29e9791894835 66 (P 0x32) (P 0x3e)) D))),(B 0x3b2c2a28221f 66 (P 0x483e3d3837322f23) (B 0x3e3823 96 (P 0x8e8c5a4d4b473c24) (B 0x4d24 77 (P 0x5e583d3937312e) (B 0x2e 99 (P 0x363021) (B 0x5e5839 74 (P 0x49372b) (B 0x3a372b 95 D (B 0x4f25 80 D (B 0x3d 84 (P 0x30) (B 0 102 (P 0x1e) D))))))))),(B 0x48443e3b33322c2a28 84 (P 0x30) D),(B 0x76523e3b3938332c 84 (P 0x3f30) D),(P 0x4f),(B 0x3e3b3938332c2a28 84 (P 0x4530) D),(P 0x4d4b47413e3b39332c2a28),(P 0x5c48473f3b37),(B 0x3b2c29221f1b1a 66 (P 0x488853443e38322e2a2823) (B 0x3e38 102 (P 0x5d4e4d47332e2d2a281e) (B 0x47 84 (P 0x564a4435) (B 0 99 (P 0x423633302e2a2821) D))))]

theorem checkHp1_m45_47_116 : checkKAll (-45) (118) 47 116 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 116)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 116)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 116)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_116 = true := by rfl

def hp1Cert_m45_47_117 : List CertTree :=
[(B 0x221f1b 110 (P 0x54403d3a2e9a4d4b3432312a201c19) (B 0x34312e2b281c19 59 (P 0x837d614e4b302a) (B 0x1e 66 (P 0x574d4b403e302a25) (B 0 80 (B 0x627d615c4b 84 (P 0x6a5e80746b605f) (P 0x37)) (B 0x4b 84 (P 0x7c5f5146403d3a37) (B 0 77 (B 0x958b7665646248 96 (P 0x5a) (P 0x45)) (B 0x48 74 (P 0x5e5d3f3d3a302d) (B 0x5e4e45423f95612d 71 (P 0x40) (B 0 96 (P 0x2a) (P 0x553c)))))))))),(B 0x4e3431 71 (P 0x433c) (B 0 77 (P 0x484539) (B 0 84 (B 0x5e51 96 (B 0x4b 95 (P 0x50) (B 0x3a 66 D (B 0 74 (P 0x4f) (B 0 80 (B 0 99 D (B 0 102 (P 0x33) (K 0))) (P 0x45))))) (P 0x39)) (P 0x676051)))),(P 0x48403e3d383634312e2b),(P 0x403f3c3936312e2b),(P 0x40),(P 0x4f4948453f3d39363431),(P 0x545041403d),(B 0x393634312e2b 84 (P 0x4643) D),(B 0x3634312e2b 74 (P 0x564f48463f3d2d) (B 0x3f 95 (P 0x4128) (B 0 66 (B 0x483e3d3a3825 71 (P 0x3c) (B 0 77 D (B 0 80 (B 0 84 (B 0 96 D (X 0 LeafCert.inExtraK0)) (P 0x45)) (P 0x5b)))) (B 0x463d25 96 (P 0x8c8b825c27) (P 0x8e4f483a3927))))),(B 0x4e34312e2b22 66 (P 0x3e3825) (B 0x25 71 (P 0x85605d592a) (B 0x2a 96 (P 0x403c27) (B 0x3927 77 (P 0x5e534f4836) (P 0x625e30))))),(B 0x4d484441403d3432312e201f1c1b 95 (P 0x3a) (P 0x54)),(B 0x473b2c2a 74 (P 0x40) (B 0 102 (P 0x33) (B 0x3f 50 (P 0x5c544b3d3427) (B 0x2e27 96 (P 0x39) (P 0x5a)))))]

theorem checkHp1_m45_47_117 : checkKAll (-45) (119) 47 117 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 117)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 117)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_117 = true := by rfl

def t_m45_47_119_0 : CertTree := (B 0x3b221b171312 102 (P 0x302d2a292421201e) (B 0x2d 66 (B 0xa9a6947d5a574d38352f2320 99 (P 0x292421) (P 0x9c97877e7b5d)) (B 0x382920 96 (B 0x60543c9e947b5c563e2a 84 (P 0x4844433f) (P 0x504d4544)) (B 0 84 (B 0xa691504a48413532 71 (B 0x603c25 59 (P 0x37312e24) (B 0 80 (P 0x37312e24) (B 0x524531 110 (P 0x19) (B 0 77 (B 0x2e 99 (X 0x24 LeafCert.inExtraK0) (X 0x24 LeafCert.inExtraK0)) (B 0x2e 99 (X 0x24 LeafCert.inExtraK0) (X 0x24 LeafCert.inExtraK0)))))) (P 0x81605f524b3c)) (B 0x4a35 99 (B 0x5f5d5950443936332421 71 (B 0x5240 110 (P 0x19) (B 0x62 59 D (B 0 80 D (B 0 77 (X 0x2e LeafCert.inExtraK0) (X 0x2e LeafCert.inExtraK0))))) (P 0x28)) D)))))
theorem ct_m45_47_119_0 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 50 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_47_119_0 = true := by rfl
def t_m45_47_119_1 : CertTree := (B 0x4e3529201c1917 50 (P 0x3d37) (B 0x22 84 (P 0x51443a393834312e2c) (B 0x4a44 99 (P 0x5348423b1b) (B 0x591b 102 (P 0x3f302e18) D))))
theorem ct_m45_47_119_1 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 59 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_47_119_1 = true := by rfl
def t_m45_47_119_2 : CertTree := (B 0x2f2a29 50 (P 0x6b5d4d4b3b252322) (B 0x5a3b3a352322 96 (P 0x6c605c56403e3624) (B 0x5c453e24 77 (P 0x2b) (P 0x5d49))))
theorem ct_m45_47_119_2 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 66 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_47_119_2 = true := by rfl
def t_m45_47_119_3 : CertTree := (B 0x523b393829242220 80 (P 0x67615c5b55544b3428) (P 0x5e58555346403a3534332e28))
theorem ct_m45_47_119_3 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 71 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_47_119_3 = true := by rfl
def t_m45_47_119_4 : CertTree := (B 0x392b29 84 (B 0x5f5749484544423f3533302c2a 71 (P 0x4b3d) (B 0x5e 50 (P 0x36) (B 0 80 D (K 0)))) D)
theorem ct_m45_47_119_4 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 77 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_47_119_4 = true := by rfl
def t_m45_47_119_5 : CertTree := (B 0x6a625f5c4a493a39 50 (P 0x614f4034) (P 0x917061434031))
theorem ct_m45_47_119_5 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 80 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_47_119_5 = true := by rfl
private abbrev v_m45_47_119_6 := verifyTree (-45) (121) 47 119 35 true (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) 
def t_m45_47_119_6l : CertTree := (P 0x4b3d)
theorem ct_m45_47_119_6l : v_m45_47_119_6 25 0x800000001000800000800000000000 0x900000801000800004800000000000 0x800004001000808000800004000 0x800004001000008000800004000 [(0x800004001000008000800004000,0)] t_m45_47_119_6l = true := by rfl
def t_m45_47_119_6r : CertTree := (B 0x3d 50 (P 0x36) (K 0))
theorem ct_m45_47_119_6r : v_m45_47_119_6 25 0x800000001000000000800000000000 0x900000801000000004800000000000 0x800004001000808000800004000 0x800004001000008000800004000 [(0x800004001000008000800004000,0)] t_m45_47_119_6r = true := by rfl
def t_m45_47_119_6 : CertTree := (B 0x575149484544423f3a39352c2b 71 t_m45_47_119_6l t_m45_47_119_6r)
theorem ct_m45_47_119_6 : v_m45_47_119_6 26 0x800000001000000000800000000000 0x900000801000800004800000000000 0x104800904321860a4c100824004820 0x104800904200000000000824004820 [(0x100000000200000000000000000020,0),(0x4000000000000800000000,0),(0x100000000000000020000000,0),(0x800000000000000004000000,0),(0x800000000000000000000004000,0),(0x4000000000000000000000000800,0)] t_m45_47_119_6 = true :=
  verifyTree_B (Pr1 := 0x800000001000000000800000000000) (Pc1 := 0x900000801000800004800000000000) (rem1 := 0x104800904321860a4c100824004820) (m1 := 0x104800904200000000000824004820) (c1 := [(0x100000000200000000000000000020,0),(0x4000000000000800000000,0),(0x100000000000000020000000,0),(0x800000000000000004000000,0),(0x800000000000000000000004000,0),(0x4000000000000000000000000800,0)]) (r2 := 0x800004001000808000800004000) (m2 := 0x800004001000008000800004000) (c2 := [(0x800004001000008000800004000,0)]) rfl rfl rfl ct_m45_47_119_6l ct_m45_47_119_6r
theorem ct_m45_47_119_6_k : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 84 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_47_119_6 = true :=
  checkOneKTree_of_verify (Pr2 := 0x800000001000000000800000000000) (Pc2 := 0x900000801000800004800000000000) (r2 := 0x104a0190c321860a4c100964224820) (m2 := 0) (c2 := []) (r3 := 0x104800904321860a4c100824004820) (m3 := 0x104800904200000000000824004820) (c3 := [(0x100000000200000000000000000020,0),(0x4000000000000800000000,0),(0x100000000000000020000000,0),(0x800000000000000004000000,0),(0x800000000000000000000004000,0),(0x4000000000000000000000000800,0)]) rfl rfl rfl ct_m45_47_119_6
def t_m45_47_119_7 : CertTree := (B 0x625a4d3b393829242220 84 (P 0x40302a) D)
theorem ct_m45_47_119_7 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 95 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_47_119_7 = true := by rfl
def t_m45_47_119_8 : CertTree := (P 0x7b5a5650453e3b39382a29)
theorem ct_m45_47_119_8 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 96 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_47_119_8 = true := by rfl
def t_m45_47_119_9 : CertTree := (B 0x6c5d3b34302b292421201c 50 (P 0x4a4739382a25) (B 0x22 96 (P 0x362725) (B 0 80 (P 0x898270614a45) (B 0 95 (P 0x4b977b5c5b544d) (B 0x62 71 (P 0x463a37352e28) (B 0x1f 84 (B 0x534a484039352c2a 77 (K 0x3a2e) (K 0x3a2e)) (B 0x4a444035332a 77 (K 0x3a2e25) (X 0x3a2e25 (LeafCert.neither [5,14] [] [5,14] [[(5,1),(44,1),(57,1),(77,1),(96,1),(116,1)],[(14,1),(35,1),(66,1),(86,1),(87,1),(107,1)]] 0x10080100c020040200100800004020 1 [])))))))))
theorem ct_m45_47_119_9 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 99 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_47_119_9 = true := by rfl
def t_m45_47_119_10 : CertTree := (B 0x2920191712 102 (P 0x45363534332d2a18) (B 0x24 66 (P 0x46454241383534332f2a1a) (B 0 84 (P 0x7d6057534a4944413b38352c) (B 0x4a35 99 (B 0x5d5951443b301b 96 D (B 0x5f504842362a 59 (P 0x4e1c) (B 0x1c 77 (P 0x584925) (B 0x5825 95 (P 0x4b) (B 0x53 71 (B 0x1f 80 (P 0x28) (X 0 LeafCert.inExtraK0)) (P 0x371f)))))) D))))
theorem ct_m45_47_119_10 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 110 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_47_119_10 = true := by rfl
def t_m45_47_119_11 : CertTree := (B 0x5d3b2c221b171312 102 (P 0x302d2a24211e) (B 0x47 99 (P 0x4a4335343331302aaf59522421) (B 0x59 84 (B 0x97482aaf4a423530 59 (P 0x8157524e3f31) (P 0xa092913f31)) D)))
theorem ct_m45_47_119_11 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 116 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_47_119_11 = true := by rfl
def t_m45_47_119_12 : CertTree := (B 0x29201b17 59 D (B 0x1e 110 (P 0x19) (B 0x341f1c 66 (P 0x23) (B 0 96 (P 0x413b38) (B 0 50 (B 0x3b8d4b2d2b15 102 (B 0x60544e3f21 71 (P 0x2a282522) (P 0x473c)) (P 0x563f252221)) (B 0x392b2715 102 (P 0x473f21) (B 0x8059433f3d36252221 71 (P 0x562a) (P 0x56482a))))))))
theorem ct_m45_47_119_12 : checkOneKTree (-45) (121) 47 119 0xb04049901124840804800000000000 0x800000000000000000800000000000 0x104a0190c321860a4c108964224820 117 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_47_119_12 = true := by rfl
def hp1Cert_m45_47_119 : List CertTree := [t_m45_47_119_0,t_m45_47_119_1,t_m45_47_119_2,t_m45_47_119_3,t_m45_47_119_4,t_m45_47_119_5,t_m45_47_119_6,t_m45_47_119_7,t_m45_47_119_8,t_m45_47_119_9,t_m45_47_119_10,t_m45_47_119_11,t_m45_47_119_12]

theorem checkHp1_m45_47_119 : checkKAll (-45) (121) 47 119 (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 119)) (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_47_119 = true := by
  have hPc : (Nat.land 0xb04049901124840804800000000000 (rangeMask 47 119)) = 0xb04049901124840804800000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) = 0x800000000000000000800000000000 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 47) (Nat.shiftLeft 1 119)) (-45))))) = 0x104a0190c321860a4c108964224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m45_47_119
  refine checkKAll_of_dirs (cs1 := [t_m45_47_119_6,t_m45_47_119_7,t_m45_47_119_8,t_m45_47_119_9,t_m45_47_119_10,t_m45_47_119_11,t_m45_47_119_12]) (aBits := [50,59,66,71,74,77,80]) (bBits := [84,92,95,96,99,102,110,116,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m45_47_119_0 ?_; refine checkKDirList_cons_tree ct_m45_47_119_1 ?_; refine checkKDirList_cons_tree ct_m45_47_119_2 ?_; refine checkKDirList_cons_tree ct_m45_47_119_3 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m45_47_119_4 ?_; refine checkKDirList_cons_tree ct_m45_47_119_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m45_47_119_6_k ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m45_47_119_7 ?_; refine checkKDirList_cons_tree ct_m45_47_119_8 ?_; refine checkKDirList_cons_tree ct_m45_47_119_9 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m45_47_119_10 ?_; refine checkKDirList_cons_tree ct_m45_47_119_11 ?_; refine checkKDirList_cons_tree ct_m45_47_119_12 ?_; rfl

def hp0Cert_m45_47 : List (List CertTree) := [hp1Cert_m45_47_84,hp1Cert_m45_47_95,hp1Cert_m45_47_96,hp1Cert_m45_47_99,hp1Cert_m45_47_102,hp1Cert_m45_47_110,hp1Cert_m45_47_116,hp1Cert_m45_47_117,hp1Cert_m45_47_119]

theorem checkHp0_m45_47 : checkHp0Cert (-45) 0xb04049901124840804800000000000 47 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [50,59,66,71,74,77,80,84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_47 = true := by
  unfold hp0Cert_m45_47
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_84 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_47_119 ?_
  rfl

def hp1Cert_m45_50_84 : List CertTree :=
[(B 0x5c59565336 74 (P 0x60403a31) (B 0x54524f4e4542403f31 66 (P 0x46) (P 0x585148))),(P 0x39),(B 0x5d555251504f4b4945423d3c3a36 66 (P 0x46) (X 0 LeafCert.inExtraK0)),(P 0x54534d4b484543403f3d3a3633),(B 0x8380504a413633 71 (B 0x745d4b43 59 D (B 0x544f 66 (P 0x46) (B 0 74 (P 0x40) (X 0 LeafCert.inExtraK0)))) (P 0x5f544b43)),(P 0x3e3c)]

theorem checkHp1_m45_50_84 : checkKAll (-45) (89) 50 84 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 84)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 84)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_84 = true := by rfl

def hp1Cert_m45_50_92 : List CertTree :=
[(B 0x5956504a3b3633322d 66 (P 0x3e2f) (B 0x458953484241 71 (B 0x5243 59 (P 0x37) (B 0 74 (P 0x40) (B 0 80 D (B 0 77 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0))))) (P 0x4b)))]

theorem checkHp1_m45_50_92 : checkKAll (-45) (97) 50 92 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 92)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_92 = true := by rfl

def hp1Cert_m45_50_96 : List CertTree :=
[(B 0x805c4e403f3d3c39 71 (B 0x615d 77 (P 0x57) (P 0x4f)) (P 0x6e61)),(B 0x59393634 77 (P 0x57413a) (B 0x7d4f423a 71 D (B 0x5a54523c 74 (P 0x3d) (P 0x3f)))),(P 0x4443)]

theorem checkHp1_m45_50_96 : checkKAll (-45) (101) 50 96 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 96)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 96)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 96)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_96 = true := by rfl

def hp1Cert_m45_50_99 : List CertTree :=
[(B 0x39343331 71 (P 0x4b494645423f) (P 0x615c4b3c)),(P 0x47464439),(B 0x5a5952504b494543 74 (P 0x3f) (B 0 77 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0))),(P 0x524a49454342),(P 0x5450),(B 0x595639 74 (P 0x4e3f) (B 0x4f 80 (P 0x3a) (B 0x544945 71 (B 0x52433c 66 D (B 0 77 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0))) (P 0x4b433c)))),(B 0x5d56443b39343331 59 (P 0x8683756130) (B 0x30 71 (B 0x4b433c 66 (P 0x4642) (B 0 74 (P 0x4e423f) (B 0 80 (P 0x5042) (B 0 77 (B 0x423d 84 (X 0x36 LeafCert.inExtraK0) (X 0x36 LeafCert.inExtraK0)) (B 0x57423d 84 (X 0x36 LeafCert.inExtraK0) (X 0x36 LeafCert.inExtraK0)))))) (P 0x746760524b433c))),(B 0x423c39 74 (P 0x776f5d43) (B 0x825d 92 (P 0x4440) (B 0x403d 71 (P 0x4b) (B 0x52 59 (P 0x3f) (P 0x61)))))]

theorem checkHp1_m45_50_99 : checkKAll (-45) (104) 50 99 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 99)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 99)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_99 = true := by rfl

def hp1Cert_m45_50_102 : List CertTree :=
[(B 0x2422 66 (P 0x88735a4d47413e382e2d25) (B 0 80 (B 0x945c5a473e342d2b 92 (P 0x6053504428) (P 0x5d5048464328)) (B 0x5a 71 (B 0x46945d5c594b473c34332e2d2a 92 (P 0x3b28) (P 0x603d28)) (B 0x4b3d3c3433 74 (P 0x3a9d98948f8161605e5c564e4d45) (B 0x612d 92 (P 0x403f9d948f605c57443b321f) (B 0x72605c57281f 84 (P 0x8e867d4f49429e545040) (B 0x97958f745852403f27 77 (P 0x37) (P 0x42)))))))),(P 0x5a4d413e31),(P 0x54887e777574605d594b48423f),(P 0x61605b5a564e4d4b48454342403f3d3c3a33),(P 0x614f4948464342413f3d3c3a393736343130),(P 0x5d5c55504b4743423f3e3d3c),(B 0x59565328 74 (P 0x807c524e4d443a31) (P 0x52498e88504e403f3a36312d)),(B 0x9d3b322421 66 (P 0x47403d3a38312e2d25) (B 0x44 80 (P 0x5c5a53503c34312d2b) (P 0x725b7d74615e585755524e4b928f88855c5a))),(B 0x8f423c39343330 77 (P 0x574f4341) (B 0x886f57 74 (P 0x82524f4e4d) (B 0x7c524e 92 (P 0x403b) (P 0x5f5b)))),(B 0x5d2d22 92 (P 0x8e898550443b34322b) (B 0x312b28 66 (P 0x8b885a574d44413e2e) (B 0x2e 96 (B 0x5a573c393433 74 D (B 0x4e45 59 (P 0x6a5e523d) (B 0x523a36 71 D (B 0 77 (P 0x48) (B 0 80 (P 0x43) (B 0 84 (P 0x3f) (X 0 LeafCert.inExtraK0))))))) (B 0x24 59 (B 0x3d3c3a3937363433 71 D (P 0x6152)) (B 0x27 74 (B 0x62564e4d 71 (P 0x4b433f) (B 0x52 77 (P 0x5b5746423d39) (P 0x555451423d39))) (B 0x624e 71 (P 0x433f) (B 0x55736160 80 (P 0x34) (P 0x3c))))))))]

theorem checkHp1_m45_50_102 : checkKAll (-45) (107) 50 102 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 102)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 102)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_102 = true := by rfl

def hp1Cert_m45_50_110 : List CertTree :=
[(B 0x4d4b443f3432 66 (P 0x3e3a38) (B 0x41 71 (P 0x433d37) (B 0 74 (P 0x463a) (B 0 77 (P 0x4f3a) (B 0 92 (B 0x524940 80 D (B 0 84 (P 0x42) (B 0 99 (P 0x33) D))) (P 0x5b52403a)))))),(P 0x4b474441),(P 0x5544),(P 0x564d4544413c37),(B 0x4d413a 66 (P 0x5a53473e) (P 0x533e))]

theorem checkHp1_m45_50_110 : checkKAll (-45) (115) 50 110 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 110)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 110)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_110 = true := by rfl

def hp1Cert_m45_50_116 : List CertTree :=
[(B 0x472c231a191613 66 (P 0x4b443e3d3b3a38342f2e2b17) (B 0x3e 96 (P 0x483c3b3a34332e2b1b) (B 0x4d 99 (P 0x45393834302e2b18) (B 0x38 84 (P 0x5648413b342e2b29) (B 0x27 102 (P 0x5351423b361e15) D))))),(B 0x854b3e3836322f2d2c2825 77 (P 0x3a2e) (B 0x5c462e 80 (P 0x47) (P 0x5531))),(B 0x5c3e3c3b38362d2c23 84 (P 0x483027) D),(B 0x5c4f3e3c3b38362d2c23 84 (P 0x423327) D),(P 0x9a8e6d615c433e3c3b3836342e2d2c),(P 0x29),(B 0x5c403e3c3b38362d2c23 84 (P 0x483027) D),(B 0x5f5c5a524d48473e3c3b36342d2c28 77 (P 0x83615e) (P 0x2e)),(B 0x5d2c1e1a16 66 (P 0x4b3f3d3b382f2e201f17) (B 0x473b23 84 (P 0x48413f3834322d29) (B 0 96 (B 0x5a564d3f3c34312e1b 74 D (B 0x4e 77 (P 0x48) (B 0 80 (P 0x3d) (B 0 92 D (B 0 99 (X 0 LeafCert.inExtraK0) (P 0x30)))))) (B 0x564e4d27 80 (P 0x9a715c5a4b3c3425) (B 0x528f5c55544b443c3425 77 (P 0x3d2e) (P 0x61604822)))))),(B 0x473b342e2c27 66 (P 0x4b44413e38322f) (B 0x3e38 96 (P 0x36988e8c625f4d3c) (B 0x4d 84 (P 0x484441) (B 0 99 (P 0x53515039) (B 0 102 (P 0x3633302d) D)))))]

theorem checkHp1_m45_50_116 : checkKAll (-45) (121) 50 116 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 116)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 116)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 116)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_116 = true := by rfl

def hp1Cert_m45_50_117 : List CertTree :=
[(B 0x4e2b2822211f 66 (P 0x5a4b47413e3d3a34322e25) (B 0 80 (B 0x3a94917a5c47 71 (P 0x5d) (B 0x3c 96 (P 0x2a) (B 0x43 74 (P 0x602d) (P 0x5a2d)))) (B 0x4b 92 (B 0x3a34312e 84 (P 0x8e88855f5950) (B 0x5037 102 (P 0x646224) (B 0x613624 71 D (P 0x865e51)))) (B 0x94918b5c2e 84 (P 0x7c59403d37) (B 0 74 (P 0x6192887f7c6240) (B 0x40 102 (P 0x7354493f2d24) (B 0x2d24 71 (P 0x5889615e525133) (B 0x52 96 (P 0x2a) (B 0x5b453c33 99 (B 0x5827 77 (P 0x30) (P 0x4639)) D))))))))),(P 0x4b47433e3d3a343231),(P 0x4b48463c),(B 0x4d31 84 (B 0x5936 80 (P 0x5c4b3c3a) (B 0x71605d504b3a 71 D (P 0x5f5b524533))) D),(B 0x4b4a46423f3934 71 (P 0x67605d5a48) (P 0x6660524f4845)),(P 0x6662554b47463d3c3a34),(P 0x40),(B 0x56534b3431 71 (P 0x5c5a45403f3c) (P 0x54)),(P 0x4b48463c),(B 0x4e34312b28 80 (P 0x423d3c3a) (B 0x4b 96 (B 0x7f5c3933 74 (P 0x402d) (P 0x55544f2d)) (B 0 71 (P 0x2a) (B 0x54433c33 74 (P 0x835b73625d552d) (P 0x735d5b57452d))))),(B 0x4e312b28 66 (P 0x3e3d3a34322e25) (B 0 77 (B 0x3d3a342e 92 (P 0x5f5750) (P 0x7f5a5737)) (B 0 92 (B 0x61533d342e 84 (P 0x7a595048) (P 0x625048)) (B 0x3d2e 80 (P 0x8e8b7a5f5c5a47) (B 0x5a4b 84 (P 0x408e8b5644) (B 0x918b56 74 (P 0x4946403f) (P 0x52493f2d))))))),(B 0x4d4b3d3a343331 66 (P 0x473e) (B 0x3e 96 (P 0x5c54) (P 0x54))),(B 0x473b342b24232221 66 (P 0x4b9888534d4138332f) (B 0x3e38 96 (P 0x3c332d) (B 0x5633 110 (P 0x542e25) (B 0x94805c5a2e 99 (P 0x4230) (P 0x6230)))))]

theorem checkHp1_m45_50_117 : checkKAll (-45) (122) 50 117 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 117)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 117)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_117 = true := by rfl

def hp1Cert_m45_50_119 : List CertTree :=
[(B 0x403b2b292522201f1e 71 (P 0x342e2d) (B 0x3c28 102 (P 0x302e2d24) (B 0x4b2d 84 (P 0x4a3f3735) (B 0x978e74613f 99 (P 0x33) D)))),(B 0x9d574d38352f2d2322 59 D (B 0x3d29 96 (P 0x5c3e27) (B 0x805f3e27 92 (P 0x5649) (P 0x3b)))),(B 0x9d594b3b38342d29 84 (B 0x443c3532 59 (P 0x3e37) (B 0x7653 80 (P 0x31) (B 0 96 D (B 0 92 (B 0x676050 77 (X 0x2e LeafCert.inExtraK0) (X 0x2e LeafCert.inExtraK0)) (B 0x605250 77 (X 0x2e LeafCert.inExtraK0) (X 0x2e LeafCert.inExtraK0)))))) D),(B 0x5e4b4a433c3b38 59 (P 0x524f4940) (P 0x524f4937)),(B 0x554b4a433c3b38 84 (P 0x4f3532) D),(P 0x4a4443413c3b3836),(P 0x73615e4b4a433c3b38),(P 0x4a4845433e3c3b3938362d2a29),(B 0x6c5d3b332d29 59 (P 0x3f3c30) (B 0x81767262 71 (B 0x4b 80 (P 0x31) (B 0 96 (P 0x2a) (B 0 77 (B 0x5742 92 (B 0x432e 84 (X 0x35 LeafCert.inExtraK0) (X 0x35 LeafCert.inExtraK0)) (B 0x3d2e 84 (X 0x35 LeafCert.inExtraK0) (X 0x35 LeafCert.inExtraK0))) (B 0x5742 92 (B 0x432e 84 (X 0x35 LeafCert.inExtraK0) (X 0x35 LeafCert.inExtraK0)) (B 0x3d2e 84 (X 0x35 LeafCert.inExtraK0) (X 0x35 LeafCert.inExtraK0)))))) (P 0x28))),(B 0x3b2b292522201f1e 66 (P 0x3e3d3a382f2e2d23) (B 0x3e38 99 (P 0x6c5d3c3927) (B 0x4427 84 (P 0x50413735) (B 0x4a 102 (P 0x3f3d3a302e2d24) D)))),(B 0x2c1e171615 102 (P 0x3f3d3c3836353433302d272521) (B 0x4b2d 99 (P 0x7b62595547423b363433272524) (B 0x5934 84 (P 0x50403d9d948f4a4847423b35) D))),(B 0x2922212017 116 (P 0x16) (B 0x3b1f 66 (P 0x23) (B 0x38 102 (P 0x472d24) (B 0x4b2d24 96 (P 0x41) (P 0x56)))))]

theorem checkHp1_m45_50_119 : checkKAll (-45) (124) 50 119 (Nat.land 0xb04049901124840804800000000000 (rangeMask 50 119)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 119)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_50_119 = true := by rfl

def hp0Cert_m45_50 : List (List CertTree) := [hp1Cert_m45_50_84,hp1Cert_m45_50_92,hp1Cert_m45_50_96,hp1Cert_m45_50_99,hp1Cert_m45_50_102,hp1Cert_m45_50_110,hp1Cert_m45_50_116,hp1Cert_m45_50_117,hp1Cert_m45_50_119]

theorem checkHp0_m45_50 : checkHp0Cert (-45) 0xb04049901124840804800000000000 50 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [59,66,71,74,77,80,84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_50 = true := by
  unfold hp0Cert_m45_50
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_92 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_50_119 ?_
  rfl

def hp1Cert_m45_59_84 : List CertTree :=
[(P 0x4d48443f3e),(P 0x52504e47464543),(P 0x7b4d7f49453f8f8e8b8559534e44),(B 0x74716d5f5756504a4841 71 D (B 0x60 74 (P 0x49) (K 0))),(P 0x57817e5956533e30)]

theorem checkHp1_m45_59_84 : checkKAll (-45) (98) 59 84 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 84)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 84)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_84 = true := by rfl

def hp1Cert_m45_59_92 : List CertTree :=
[(P 0x6e5c544e4746),(B 0x56535048454241403b363231 74 (P 0x4e) (B 0x4f4e 71 D (P 0x605e)))]

theorem checkHp1_m45_59_92 : checkKAll (-45) (106) 59 92 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 92)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 92)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 92)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_92 = true := by rfl

def hp1Cert_m45_59_95 : List CertTree :=
[(P 0x71574e4d44),(P 0x53504e4d48443f3835302f),(B 0x4588614e403f22 84 (P 0x484642) D)]

theorem checkHp1_m45_59_95 : checkKAll (-45) (109) 59 95 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 95)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 95)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 95)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_95 = true := by rfl

def hp1Cert_m45_59_96 : List CertTree :=
[(P 0x44403f3e),(P 0x56544d4b48),(P 0x7062615c5857524e4b4645403f363331),(B 0x55504e4b3e393633 71 (P 0x524f) D),(P 0x8e7b5c595653503c392b),(B 0x4e403f3c3b 84 (B 0x5653 71 (P 0x5d52) (P 0x42)) D),(B 0x5c4e403f3c3938 84 (B 0x5650 71 (P 0x43) (P 0x42)) D)]

theorem checkHp1_m45_59_96 : checkKAll (-45) (110) 59 96 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 96)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 96)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 96)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_96 = true := by rfl

def hp1Cert_m45_59_99 : List CertTree :=
[(B 0x4e4644403f3e3a39 71 (P 0x5242) (P 0x575542)),(P 0x7f7360594e47433f3734),(B 0x5d4e3f 66 (P 0x5752504d47444137) (B 0x8561564437 80 (P 0x4b49463c3a) (P 0x67625554493a))),(B 0x88534241 66 (P 0x4d484644) (B 0x6046 74 (P 0x514948) (B 0x574e4948403f 80 (P 0x43) (K 0x45)))),(P 0x4b3c),(B 0x8581615956534e3f 66 (P 0x5e5b57504f4d) (B 0x5e7d7c4f 80 (P 0x43) (B 0x45 77 (K 0x4642) (K 0x4642)))),(B 0x8844403a39 74 (P 0x5f6e62544f4e48) (B 0x4e 80 (P 0x4b463f) (B 0x605b5554 77 (P 0x42) (P 0x80585746)))),(B 0x5d4e3f383431302f 66 (P 0x5a4d4132) (P 0x726e6b62605c4d41)),(B 0x39 71 (P 0x4b3c) (B 0x8f403c 74 (P 0x4b) (B 0x5d4e 66 (P 0x44413e3d) (B 0x62613d 80 (P 0x82554b47) (P 0x554b)))))]

theorem checkHp1_m45_59_99 : checkKAll (-45) (113) 59 99 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 99)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 99)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_99 = true := by rfl

def t_m45_59_102_0 : CertTree := (B 0x4d44413f3e3d38 80 (P 0x55) (P 0x54))
theorem ct_m45_59_102_0 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 66 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_59_102_0 = true := by rfl
def t_m45_59_102_1 : CertTree := (B 0x5d59423f 66 (P 0x494644) (B 0x7f6050 80 D (P 0x5855514b)))
theorem ct_m45_59_102_1 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 71 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_59_102_1 = true := by rfl
def t_m45_59_102_2 : CertTree := (B 0x60564e44403631 66 (P 0x8b7873625e5a57413e) (B 0x61524d3a 84 (P 0x535150) (P 0x513f)))
theorem ct_m45_59_102_2 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 74 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_59_102_2 = true := by rfl
private abbrev v_m45_59_102_3 := verifyTree (-45) (116) 59 102 18 false (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) 
def t_m45_59_102_3l : CertTree := (P 0x4533)
theorem ct_m45_59_102_3l : v_m45_59_102_3 25 0x40000120000800000000000000 0x40800120040800000000000000 0x200008101020048900020000800 0x200000001000040100000000800 [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)] t_m45_59_102_3l = true := by rfl
def t_m45_59_102_3rl : CertTree := (P 0x5b58545046423e)
theorem ct_m45_59_102_3rl : v_m45_59_102_3 24 0x40000020040800000000000000 0x40800020040800000000000000 0x200008101020048900020000800 0x200000001000040100000000800 [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)] t_m45_59_102_3rl = true :=
  verifyTree_P (Pr1 := 0x40800020040800000000000000) (Pc1 := 0x40800020040800000000000000) (rem1 := 0x200008101020048900020000800) (m1 := 0x200000001000040100000000800) (c1 := [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m45_59_102_3rr : CertTree := (K 0x625f5b464237)
theorem ct_m45_59_102_3rr : v_m45_59_102_3 24 0x40000020000800000000000000 0x40800020000800000000000000 0x200008101020048900020000800 0x200000001000040100000000800 [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)] t_m45_59_102_3rr = true :=
  verifyTree_K (Pr1 := 0x40000020000800000000000000) (Pc1 := 0x40000020000800000000000000) (rem1 := 0x200008101020048900020000800) (m1 := 0x200000001000040100000000800) (c1 := [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)]) (r2 := 0x200008101000040900000000800) (m2 := 0x200008101000040900000000800) (c2 := [(0x8001000000900000000000,0x200000100000040000000000800)]) rfl rfl rfl
def t_m45_59_102_3r : CertTree := (B 0 66 t_m45_59_102_3rl t_m45_59_102_3rr)
theorem ct_m45_59_102_3r : v_m45_59_102_3 25 0x40000020000800000000000000 0x40800020040800000000000000 0x200008101020048900020000800 0x200000001000040100000000800 [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)] t_m45_59_102_3r = true :=
  verifyTree_B (Pr1 := 0x40000020000800000000000000) (Pc1 := 0x40800020040800000000000000) (rem1 := 0x200008101020048900020000800) (m1 := 0x200000001000040100000000800) (c1 := [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)]) (r2 := 0x200008101020048900020000800) (m2 := 0x200000001000040100000000800) (c2 := [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_3rl ct_m45_59_102_3rr
def t_m45_59_102_3 : CertTree := (B 0x5e5753514f4843403f3a3631 80 t_m45_59_102_3l t_m45_59_102_3r)
theorem ct_m45_59_102_3 : v_m45_59_102_3 26 0x40000020000800000000000000 0x40800120040800000000000000 0x20080c30586004c908860200800 0x200800000000000000000200800 [(0x800000000000000000200000,0),(0x200000000000000000000000800,0)] t_m45_59_102_3 = true :=
  verifyTree_B (Pr1 := 0x40000020000800000000000000) (Pc1 := 0x40800120040800000000000000) (rem1 := 0x20080c30586004c908860200800) (m1 := 0x200800000000000000000200800) (c1 := [(0x800000000000000000200000,0),(0x200000000000000000000000800,0)]) (r2 := 0x200008101020048900020000800) (m2 := 0x200000001000040100000000800) (c2 := [(0x1000000100000000000,0x40000000000000),(0x200000000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_3l ct_m45_59_102_3r
theorem ct_m45_59_102_3_k : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 77 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_59_102_3 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000020000800000000000000) (Pc2 := 0x40800120040800000000000000) (r2 := 0x20190c30586004c908864220800) (m2 := 0) (c2 := []) (r3 := 0x20080c30586004c908860200800) (m3 := 0x200800000000000000000200800) (c3 := [(0x800000000000000000200000,0),(0x200000000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_3
def t_m45_59_102_4 : CertTree := (B 0x705a4f473e34 66 D (B 0x715c 77 (P 0x5749) (K 0x49)))
theorem ct_m45_59_102_4 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 80 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) false t_m45_59_102_4 = true := by rfl
def t_m45_59_102_5 : CertTree := (B 0x845e5653514843403f3631 66 (P 0x7c5f54504d423e) (B 0x7c57504237 80 (P 0x45) (P 0x5446)))
theorem ct_m45_59_102_5 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 84 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_59_102_5 = true := by rfl
private abbrev v_m45_59_102_6 := verifyTree (-45) (116) 59 102 10 true (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) 
def t_m45_59_102_6l : CertTree := (P 0x4b3c2a)
theorem ct_m45_59_102_6l : v_m45_59_102_6 25 0x40100000800800000000000000 0x40901124840800000000000000 0x20080832586004c108924000800 0x200800200800000000800000800 [(0x200800000000800000000,0),(0x200800000000000000000000800,0)] t_m45_59_102_6l = true := by rfl
def t_m45_59_102_6rl : CertTree := (P 0x5350474641)
theorem ct_m45_59_102_6rl : v_m45_59_102_6 24 0x40100000040800000000000000 0x40901124040800000000000000 0x20080832186004c100924000800 0x200800200800000000800000800 [(0x200800000000800000000,0),(0x200800000000000000000000800,0)] t_m45_59_102_6rl = true := by rfl
def t_m45_59_102_6rrl : CertTree := (B 0x7f715a504f3433 77 D (P 0x5e))
theorem ct_m45_59_102_6rrl : v_m45_59_102_6 23 0x40100100000800000000000000 0x40101124000800000000000000 0x20080832186004c100924000800 0x200800200800000000800000800 [(0x200800000000800000000,0),(0x200800000000000000000000800,0)] t_m45_59_102_6rrl = true := by rfl
def t_m45_59_102_6rrrl : CertTree := (B 0x5341 77 D (P 0x42))
theorem ct_m45_59_102_6rrrl : v_m45_59_102_6 22 0x40101000000800000000000000 0x40101024000800000000000000 0x200808121000040100024000800 0x200800000000000000000000800 [(0x200800000000000000000000800,0)] t_m45_59_102_6rrrl = true := by rfl
def t_m45_59_102_6rrrr : CertTree := (B 0x53 77 (B 0x589586625142 74 D (P 0x2d)) (B 0x62585130 74 D (K 0x5b493a)))
theorem ct_m45_59_102_6rrrr : v_m45_59_102_6 22 0x40100000000800000000000000 0x40100024000800000000000000 0x200808121000040100024000800 0x200800000000000000000000800 [(0x200800000000000000000000800,0)] t_m45_59_102_6rrrr = true := by rfl
def t_m45_59_102_6rrr : CertTree := (B 0x5e5480765a33 84 t_m45_59_102_6rrrl t_m45_59_102_6rrrr)
theorem ct_m45_59_102_6rrr : v_m45_59_102_6 23 0x40100000000800000000000000 0x40101024000800000000000000 0x20080832186004c100924000800 0x200800200800000000800000800 [(0x200800000000800000000,0),(0x200800000000000000000000800,0)] t_m45_59_102_6rrr = true :=
  verifyTree_B (Pr1 := 0x40100000000800000000000000) (Pc1 := 0x40101024000800000000000000) (rem1 := 0x20080832186004c100924000800) (m1 := 0x200800200800000000800000800) (c1 := [(0x200800000000800000000,0),(0x200800000000000000000000800,0)]) (r2 := 0x200808121000040100024000800) (m2 := 0x200800000000000000000000800) (c2 := [(0x200800000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_6rrrl ct_m45_59_102_6rrrr
def t_m45_59_102_6rr : CertTree := (B 0 80 t_m45_59_102_6rrl t_m45_59_102_6rrr)
theorem ct_m45_59_102_6rr : v_m45_59_102_6 24 0x40100000000800000000000000 0x40901124000800000000000000 0x20080832186004c100924000800 0x200800200800000000800000800 [(0x200800000000800000000,0),(0x200800000000000000000000800,0)] t_m45_59_102_6rr = true :=
  verifyTree_B (Pr1 := 0x40100000000800000000000000) (Pc1 := 0x40101124000800000000000000) (rem1 := 0x20080832186004c100924000800) (m1 := 0x200800200800000000800000800) (c1 := [(0x200800000000800000000,0),(0x200800000000000000000000800,0)]) (r2 := 0x20080832186004c100924000800) (m2 := 0x200800200800000000800000800) (c2 := [(0x200800000000800000000,0),(0x200800000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_6rrl ct_m45_59_102_6rrr
def t_m45_59_102_6r : CertTree := (B 0x815d 66 t_m45_59_102_6rl t_m45_59_102_6rr)
theorem ct_m45_59_102_6r : v_m45_59_102_6 25 0x40100000000800000000000000 0x40901124040800000000000000 0x20080832586004c108924000800 0x200800200800000000800000800 [(0x200800000000800000000,0),(0x200800000000000000000000800,0)] t_m45_59_102_6r = true :=
  verifyTree_B (Pr1 := 0x40100000000800000000000000) (Pc1 := 0x40901124040800000000000000) (rem1 := 0x20080832586004c108924000800) (m1 := 0x200800200800000000800000800) (c1 := [(0x200800000000800000000,0),(0x200800000000000000000000800,0)]) (r2 := 0x20080832186004c100924000800) (m2 := 0x200800200800000000800000800) (c2 := [(0x200800000000800000000,0),(0x200800000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_6rl ct_m45_59_102_6rr
def t_m45_59_102_6 : CertTree := (B 0x403b363231 71 t_m45_59_102_6l t_m45_59_102_6r)
theorem ct_m45_59_102_6 : v_m45_59_102_6 26 0x40100000000800000000000000 0x40901124840800000000000000 0x20080c32586004c108964200800 0x200000000000000000000000800 [(0x200000000000000000000000800,0)] t_m45_59_102_6 = true :=
  verifyTree_B (Pr1 := 0x40100000000800000000000000) (Pc1 := 0x40901124840800000000000000) (rem1 := 0x20080c32586004c108964200800) (m1 := 0x200000000000000000000000800) (c1 := [(0x200000000000000000000000800,0)]) (r2 := 0x20080832586004c108924000800) (m2 := 0x200800200800000000800000800) (c2 := [(0x200800000000800000000,0),(0x200800000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_6l ct_m45_59_102_6r
theorem ct_m45_59_102_6_k : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 92 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_59_102_6 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40100000000800000000000000) (Pc2 := 0x40901124840800000000000000) (r2 := 0x20180c32586004c108964220800) (m2 := 0) (c2 := []) (r3 := 0x20080c32586004c108964200800) (m3 := 0x200000000000000000000000800) (c3 := [(0x200000000000000000000000800,0)]) rfl rfl rfl ct_m45_59_102_6
def t_m45_59_102_7 : CertTree := (B 0x6b5c4d413d38 71 (P 0x4b3c) (B 0x5d 74 (P 0x4e) (B 0x3f 80 (P 0x5550) (B 0x46 84 (B 0x71605f50 77 (P 0x42) (P 0x49)) (B 0x5450 77 (P 0x5b42) (B 0x42 92 (P 0x493a) (K 0x3a)))))))
theorem ct_m45_59_102_7 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 95 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_59_102_7 = true := by rfl
def t_m45_59_102_8 : CertTree := (B 0x3931 71 (B 0x5d593c 80 (P 0x7155524b33) (B 0x4b4734 74 (P 0x4e3d3a2d) (B 0 92 (P 0x49403f3b3a28) (B 0x523f3a 95 (B 0x615c585651452b 66 (P 0x32) (P 0x25)) (B 0x2b 66 (P 0x5a5846443e3d3825) (B 0x61585180755c55 77 (B 0 84 (P 0x423630) (P 0x3736)) (P 0x3d))))))) (B 0x5d3c2a 74 (P 0x62605654514e4b423f3a) (B 0x56403f 66 (P 0x4b4745423d) (B 0 92 (B 0x616044 77 D (B 0 84 (P 0x42) (P 0x5349))) (B 0x61603a 80 (B 0x4b45 95 D (B 0x46 77 (P 0x6a6248) (B 0x48 84 (P 0x42) (K 0x49)))) (B 0x554b 77 (P 0x5748) (B 0x48 84 (P 0x42) (B 0x49 95 (K 0x4637) (K 0x4637)))))))))
theorem ct_m45_59_102_8 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 96 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_59_102_8 = true := by rfl
def t_m45_59_102_9 : CertTree := (B 0x5d3331302d 74 (B 0x62605754807d4e423f3936 96 (P 0x2e) (P 0x5f564d)) (B 0x3f 96 (B 0x3936342e 71 (B 0x595243 80 (P 0x554845) (B 0x61554b 84 (B 0x5345 77 D (P 0x42)) (P 0x5f4645))) (P 0x5a544b4845423c)) (B 0x8f39 71 (P 0x5654514b48423c34) (B 0x34 80 (P 0x7d705a4b403e) (P 0x807d61565540)))))
theorem ct_m45_59_102_9 : checkOneKTree (-45) (116) 59 102 0x49901124840800000000000000 0x40000000000800000000000000 0x20190c32586004c908964220800 99 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) true t_m45_59_102_9 = true := by rfl
def hp1Cert_m45_59_102 : List CertTree := [t_m45_59_102_0,t_m45_59_102_1,t_m45_59_102_2,t_m45_59_102_3,t_m45_59_102_4,t_m45_59_102_5,t_m45_59_102_6,t_m45_59_102_7,t_m45_59_102_8,t_m45_59_102_9]

theorem checkHp1_m45_59_102 : checkKAll (-45) (116) 59 102 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 102)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 102)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_102 = true := by
  have hPc : (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 102)) = 0x49901124840800000000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 102)) = 0x40000000000800000000000000 := by rfl
  have hRem : (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 102)) (-45))))) = 0x20190c32586004c908964220800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m45_59_102
  refine checkKAll_of_dirs (cs1 := [t_m45_59_102_5,t_m45_59_102_6,t_m45_59_102_7,t_m45_59_102_8,t_m45_59_102_9]) (aBits := [66,71,74,77,80]) (bBits := [84,92,95,96,99]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m45_59_102_0 ?_; refine checkKDirList_cons_tree ct_m45_59_102_1 ?_; refine checkKDirList_cons_tree ct_m45_59_102_2 ?_; refine checkKDirList_cons_tree ct_m45_59_102_3_k ?_; refine checkKDirList_cons_tree ct_m45_59_102_4 ?_; rfl
  · refine checkKDirList_cons_tree ct_m45_59_102_5 ?_; refine checkKDirList_cons_tree ct_m45_59_102_6_k ?_; refine checkKDirList_cons_tree ct_m45_59_102_7 ?_; refine checkKDirList_cons_tree ct_m45_59_102_8 ?_; refine checkKDirList_cons_tree ct_m45_59_102_9 ?_; rfl

def hp1Cert_m45_59_110 : List CertTree :=
[(B 0x473e 71 (P 0x5d5c5a5943) (B 0x37 95 (P 0x746e5a554d) (B 0x41 77 (P 0x55545344) (B 0 80 (P 0x605f5c5552514e3f) (B 0 96 (P 0x4f4b4439) (B 0x5c 99 (P 0x54534f4836) (P 0x715f575536))))))),(B 0x3e322720 84 (B 0x4429 96 (B 0x3c39362a1e 74 (P 0x2d2b28) (B 0x4b48379d8475725d564d2b 77 (P 0x4f4330) (P 0x433a30))) (P 0x4d4543413f3534302a1e)) D),(B 0x5c4e4d413f3e373230 80 (P 0x5855494631) (P 0x5e5855494631)),(B 0x625c4d44433f3e3230 74 (P 0x4f494037) (P 0x6a615e4f494037)),(B 0x5f4d4b473e32302827 84 (P 0x454441403f3529) D),(P 0x4d45422a),(B 0x5c584d443f3e3230 84 (P 0x42414035) D),(B 0x5a4e4d413f3e373230 84 (P 0x4435) D),(B 0x3c39322820 84 (B 0x59442a29 74 (P 0x4d482d) (B 0x564e4d 95 (P 0x1f) (B 0x418f615c50 80 (P 0x474525) (B 0x55544b493a3725 77 (P 0x30) (B 0 92 (P 0x22) (K 0)))))) D),(P 0x81726c62605d4e3f3e323029),(B 0x3e3231 74 (P 0x4e4d4140) (B 0x3f 71 (P 0x49434134) (B 0 95 (P 0x464140) (B 0x37 80 (P 0x4d4640) (B 0x886f5d40 99 (P 0x5e4d4233) (B 0 84 (B 0x5e5c58545041 77 (B 0 92 (B 0 96 (P 0x36) (X 0 LeafCert.inExtraK0)) (P 0x3a)) (P 0x42)) (B 0x5341 96 (B 0x4536 77 (P 0x5b42) (B 0x42 92 (P 0x513a) (K 0x3a))) (B 0x4536 77 (P 0x5b42) (B 0x42 92 (P 0x513a) (K 0x3a))))))))))]

theorem checkHp1_m45_59_110 : checkKAll (-45) (124) 59 110 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 110)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 110)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 110)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_110 = true := by rfl

def hp1Cert_m45_59_116 : List CertTree :=
[(B 0x3e3d3b3a 102 (B 0x3f 74 (P 0x40) (B 0 77 (P 0x43) (B 0 80 (B 0 84 (P 0x4a) (B 0 92 (P 0x50) (B 0 95 (B 0 96 D (B 0 99 (P 0x42) (X 0 (LeafCert.inLossNotExtra [44] [(65,[(-44,-1)])] [65] [[(44,1),(51,1),(65,2),(72,1),(86,1)]])))) (P 0x46)))) (P 0x5c54)))) (P 0x544e3f)),(B 0x4e473e3b2c2b2723 84 (P 0x413829) (B 0x543f 99 (P 0x3921) D)),(B 0x47433f3e3b382c2b2723 84 (P 0x29) D),(P 0x5e5c5b554f47463f3e3b3a383736342c2b27),(P 0x615e5c584f47403f3e3b3a3837362c),(P 0x58554f47463f3e3b3a383736342c2b27),(P 0x47),(B 0x5d473b2c2b2723 96 (P 0x4b453c24) (B 0x56 99 (P 0x42) (B 0x5c4d3836 84 (P 0x29) (P 0x57)))),(B 0x2c1c1a 99 (P 0x4847423d3a21) (B 0x27 96 (P 0x564e4d4b473d3b3a2a) (B 0 84 (P 0x504e4d4a473d3b3a3529) (B 0x29 102 (P 0x5347453f3d3b3a241e) D))))]

theorem checkHp1_m45_59_116 : checkKAll (-45) (130) 59 116 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 116)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 116)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 116)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_116 = true := by rfl

def hp1Cert_m45_59_117 : List CertTree :=
[(B 0x884e4441403e3a 95 (B 0x4d 71 (P 0x3c) (B 0 74 (B 0 102 (P 0x46) (P 0x3f)) (P 0x62))) (P 0x544d)),(B 0x594e43 66 (P 0x8b5c4137) (B 0x3a37 80 D (B 0 96 D (B 0x7f513c 77 (P 0x58) (P 0x58))))),(B 0x56514e3f3331302d 84 (P 0x8e54468f80737061605944) (B 0x807f548e44 99 (P 0x62615d) D)),(B 0x8f4e3931 66 (P 0x6258488b605f41403e3d) (B 0 95 (P 0x342f) (B 0x608b85413d 92 (P 0x716d5f5e574842) (B 0 84 (B 0x8e5f5751504f 74 (P 0x4642) (P 0x3f)) (B 0x7f5f5737 74 (P 0x3f) D))))),(B 0x4b434036 95 (B 0x5a5250 66 D (B 0 74 (B 0 77 (P 0x57) (B 0 84 (P 0x5f) (B 0 92 (P 0x49) (K 0)))) (P 0x54))) (P 0x5046)),(B 0x5e76595653504e403a 66 (P 0x3e) (P 0x868051)),(B 0x5653504e403a 66 (P 0x473e) (P 0x7a6e5f468651)),(P 0x4e4b),(B 0x4b434036 95 (P 0x5c5a5250) (P 0x5046)),(B 0x8f4e3931 66 (P 0x6258488b605f41403e3d) (B 0 95 (P 0x342f) (B 0x608b85413d 92 (P 0x514842) (B 0 84 (B 0x8e5751504f 74 (P 0x544642) (P 0x3f)) (B 0x7f5f5737 74 (P 0x3f) (B 0x5e42 80 (P 0x5a) (P 0x5845))))))),(B 0x807f548e56514e3f3331302d 96 (P 0x4d4b4036) (B 0x60 80 (P 0x2e) (B 0x8f55 66 D (B 0x735a 92 (B 0x44 84 D (P 0x32)) (P 0x44))))),(B 0x884e4d4441403e3a 71 (P 0x3c) (B 0 80 D (B 0 84 (P 0x50) (B 0 92 (P 0x51) (B 0 77 (P 0x49) (B 0 95 (B 0 74 (B 0 96 (P 0x45) (B 0 99 (P 0x42) (B 0 102 (K 0) D))) (P 0x46)) (P 0x54))))))),(B 0x4e473b3331302c2b 77 (P 0x498d433a) (B 0x3a 99 (P 0x484239) (B 0x8f60 74 (P 0x565540) (B 0 84 (P 0x715f4a) (B 0 102 (P 0x5546453f) D)))))]

theorem checkHp1_m45_59_117 : checkKAll (-45) (131) 59 117 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 117)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 117)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 117)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_117 = true := by rfl

def hp1Cert_m45_59_119 : List CertTree :=
[(P 0x514d403f3b),(B 0x5d4e3531292220 84 (P 0x2c) (B 0x4a44 99 (P 0x3b27) (B 0x5927 102 (P 0x24) D))),(B 0x4e29 96 (P 0x4844332a) (B 0x38 99 (B 0x6c5d575348443b3027 92 (P 0x3d37) (B 0x37 80 (P 0x43) (B 0x31 95 (P 0x34) (B 0 84 (K 0x3f35) (K 0x3f35))))) (B 0x53453027 84 (B 0x5f59574a3f352c 92 (P 0x3d37) (B 0x37 80 (P 0x43) (B 0x31 95 (P 0x34) (K 0)))) D))),(B 0x433b3a3029 84 (P 0x585746443f3836352c) D),(B 0x4a4443403f3b3a3836 92 D (K 0x37)),(P 0x5e5b55534d49464543403b3a383130),(B 0x8f8b816c5d4e423b3029 95 (P 0x34) (B 0x5734 92 (P 0x3d37) (B 0x37 80 (P 0x43) (B 0x31 96 (P 0x33) (B 0 84 (K 0x3f35) (K 0x3f35)))))),(B 0x4e2922201e 84 (P 0x4a44403f3e38352c) (B 0x4a35 99 (P 0x8c5d59443b27) (B 0x74594427 102 (P 0x42402d2b24) D))),(B 0x4e3b29272220 66 (P 0x3837363523) (B 0x38 84 (P 0x4a443f373635) (B 0x4a 102 (P 0x4237362d) (B 0x47 99 (P 0x454430) D)))),(B 0x4e2b2927222120 102 (P 0x2d) (B 0x36 66 (P 0x23) (B 0 116 (P 0x1f) (B 0x38 96 (B 0x6056 71 D (P 0x4128)) (P 0x56)))))]

theorem checkHp1_m45_59_119 : checkKAll (-45) (133) 59 119 (Nat.land 0xb04049901124840804800000000000 (rangeMask 59 119)) (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 59) (Nat.shiftLeft 1 119)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_59_119 = true := by rfl

def hp0Cert_m45_59 : List (List CertTree) := [hp1Cert_m45_59_84,hp1Cert_m45_59_92,hp1Cert_m45_59_95,hp1Cert_m45_59_96,hp1Cert_m45_59_99,hp1Cert_m45_59_102,hp1Cert_m45_59_110,hp1Cert_m45_59_116,hp1Cert_m45_59_117,hp1Cert_m45_59_119]

theorem checkHp0_m45_59 : checkHp0Cert (-45) 0xb04049901124840804800000000000 59 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [66,71,74,77,80,84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_59 = true := by
  unfold hp0Cert_m45_59
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_59_119 ?_
  rfl

def hp1Cert_m45_66_84 : List CertTree :=
[]

theorem checkHp1_m45_66_84 : checkKAll (-45) (105) 66 84 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 84)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 84)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_84 = true := by rfl

def hp1Cert_m45_66_92 : List CertTree :=
[(P 0x5d594d),(P 0x695f725e55),(P 0x524b3c3b)]

theorem checkHp1_m45_66_92 : checkKAll (-45) (113) 66 92 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 92)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 92)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 92)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_92 = true := by rfl

def hp1Cert_m45_66_95 : List CertTree :=
[(B 0x7c75725a594b4442413e 74 (P 0x40) (P 0x5d524d)),(P 0x564e4d),(B 0x615b5453504f4d4947 77 (P 0x51) D),(B 0x574d4744413e3b382e2b 80 (P 0x7a7471605a555375615f5c34) (B 0x5a7f726f61545034 71 (P 0x523c2a) (B 0x854b 74 (B 0 77 (B 0 84 (X 0 LeafCert.inExtraK0) D) (P 0x5e)) (P 0x55))))]

theorem checkHp1_m45_66_95 : checkKAll (-45) (116) 66 95 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 95)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 95)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 95)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_95 = true := by rfl

def hp1Cert_m45_66_96 : List CertTree :=
[(P 0x504b464441403e3d),(B 0x413e39 84 (B 0x5944 92 (P 0x3b) (P 0x565349)) D)]

theorem checkHp1_m45_66_96 : checkKAll (-45) (117) 66 96 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 96)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 96)) (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 96)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_96 = true := by rfl

def hp1Cert_m45_66_99 : List CertTree :=
[(P 0x594d46),(P 0x5655514d494746),(P 0x53514d49),(P 0x5e5c55514d494746),(B 0x4d47 71 (P 0x594642) (P 0x5a514642))]

theorem checkHp1_m45_66_99 : checkKAll (-45) (120) 66 99 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 99)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 99)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_99 = true := by rfl

def hp1Cert_m45_66_102 : List CertTree :=
[(P 0x53),(B 0x53 74 (P 0x4e) (P 0x62))]

theorem checkHp1_m45_66_102 : checkKAll (-45) (123) 66 102 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 102)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (peelOutside (123) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 102)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_102 = true := by rfl

def hp1Cert_m45_66_110 : List CertTree :=
[(P 0x5d5a59433e3c38),(B 0x6f5d4e473f3e 84 (B 0x60 92 (P 0x53) (P 0x58)) (P 0x6260)),(B 0x514847423e 74 (P 0x45) (P 0x5c58554946)),(B 0x5c575650474441403e38322f2e 74 (P 0x807462605f534e) (P 0x767462605f53463f)),(B 0x5c575650474441403e38322f2e 74 (P 0x5b534e493d) (P 0x3f3d)),(B 0x7a6e5a4d473e3834322e29 80 (P 0x6261558e84805f525048) (B 0x7f7061545036 77 D (P 0x4f))),(B 0x55514847423e 74 (P 0x45) (P 0x5c584946)),(B 0x4e47423f3e 92 (B 0x60 84 (P 0x53) (P 0x58)) (P 0x7260))]

theorem checkHp1_m45_66_110 : checkKAll (-45) (131) 66 110 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 110)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 110)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 110)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_110 = true := by rfl

def hp1Cert_m45_66_116 : List CertTree :=
[(P 0x725d41),(P 0x39322f),(P 0x5c54473e3332),(P 0x5c585756504d4a4441403e3b38),(P 0x53504f4d4441403f3e),(B 0x5378755a554441403e3a 80 D D),(B 0x4d44413e39 80 (P 0x45) D),(B 0x59443e36 80 (P 0x42) (P 0x45)),(P 0x5b543f3e3332),(B 0x4441 77 (P 0x494342) (B 0 84 (P 0x5c504d4a) (B 0 92 (P 0x575650) (B 0 99 (P 0x554d4948) (B 0x87534f 96 (P 0x5540) (B 0x56 80 D (P 0x61)))))))]

theorem checkHp1_m45_66_116 : checkKAll (-45) (137) 66 116 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 116)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 116)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 116)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_116 = true := by rfl

def hp1Cert_m45_66_117 : List CertTree :=
[(P 0x625d4741),(P 0x5c4b47),(B 0x474441 95 (P 0x4e4d) (P 0x555453)),(B 0x413d3a 74 (P 0x725d3f) (B 0x4e3f 95 (B 0x534d 96 D (P 0x5a55)) (P 0x5a544d)))]

theorem checkHp1_m45_66_117 : checkKAll (-45) (138) 66 117 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 117)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 117)) (peelOutside (138) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 117)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_117 = true := by rfl

def hp1Cert_m45_66_119 : List CertTree :=
[(B 0x5d4d35332f2a 99 (P 0x3934) (B 0x5934 110 D (B 0x5a4b835f4129 84 (P 0x4832) (P 0x5032)))),(P 0x4d4847),(B 0x4d47403c352f 99 (P 0x5d4134) (B 0x5f4b4134 84 (P 0x32) (B 0x62594a 92 (P 0x3a) (P 0x3b)))),(B 0x8d8a87844d4a474435 92 (P 0x3f) (P 0x4840)),(P 0x4847464342413935),(P 0x423f3635),(B 0x47413e3b38353432312f 102 (P 0x4a493f3d36) (B 0x6b5c 95 (P 0x7b5953503d) (B 0x3d 96 (P 0x563c) (P 0x6c6261)))),(B 0x2f2c2825 77 (P 0x514d43403e3d39383534322b) (B 0 110 (P 0x4441403e3d3a38353432) (B 0 92 (P 0x584d4341403e3d3a) (B 0x3b 84 (B 0x4a433532 96 (P 0x4d41403e3d) (B 0x3e37 99 (P 0x5f5e5957514841) (P 0x5e5857514134))) (B 0x4a433532 95 (P 0x605e5a535040) (B 0x403d38 96 (P 0x7d735f5c59564b) (B 0x3e37 80 (P 0x6d5f5955523c) (P 0x6a609184552e)))))))),(P 0x24)]

theorem checkHp1_m45_66_119 : checkKAll (-45) (140) 66 119 (Nat.land 0xb04049901124840804800000000000 (rangeMask 66 119)) (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 119)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 66) (Nat.shiftLeft 1 119)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_66_119 = true := by rfl

def hp0Cert_m45_66 : List (List CertTree) := [hp1Cert_m45_66_84,hp1Cert_m45_66_92,hp1Cert_m45_66_95,hp1Cert_m45_66_96,hp1Cert_m45_66_99,hp1Cert_m45_66_102,hp1Cert_m45_66_110,hp1Cert_m45_66_116,hp1Cert_m45_66_117,hp1Cert_m45_66_119]

theorem checkHp0_m45_66 : checkHp0Cert (-45) 0xb04049901124840804800000000000 66 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [71,74,77,80,84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_66 = true := by
  unfold hp0Cert_m45_66
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_66_119 ?_
  rfl

def hp1Cert_m45_71_84 : List CertTree :=
[(B 0x827e7b5d54535251504d4b484544423f 80 (P 0x55) (P 0x61605a)),(P 0x605f5e5b5a555452514f4b4a31),(P 0x53524b403e3c)]

theorem checkHp1_m45_71_84 : checkKAll (-45) (110) 71 84 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 84)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 84)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 84)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_84 = true := by rfl

def hp1Cert_m45_71_92 : List CertTree :=
[(B 0x625d56544b4744423f3b2d 84 (P 0x453027) D),(B 0x534744403c3b392a 80 (P 0x8b7367615f5b5a5855504b48463d373431) (P 0x585552504b4943423d3a37342b28)),(P 0x5f5e5653)]

theorem checkHp1_m45_71_92 : checkKAll (-45) (118) 71 92 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 92)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 92)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 92)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_92 = true := by rfl

def hp1Cert_m45_71_95 : List CertTree :=
[(B 0x6b5d5c4e4d4b42413f382f2d 84 (P 0x51333027) D),(B 0x6b5c4d413c39382f 84 (P 0x48444342302c2a) D),(B 0x976b625c504d43413c382f 74 (P 0x4946423d3a373634312d) (P 0x585534312b)),(P 0x5a5553524443352c),(B 0x71627a6e6b5d5c4d413f382f 84 (P 0x51333027) D)]

theorem checkHp1_m45_71_95 : checkKAll (-45) (121) 71 95 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 95)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 95)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 95)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_95 = true := by rfl

def hp1Cert_m45_71_96 : List CertTree :=
[(B 0x5d5c5342312825 84 (P 0x736d605f564944) D),(P 0x615b474645423e3d3c39342e28),(P 0x5b57565452514f4b494846454443423d3c392b),(P 0x5352444332),(B 0x5c59413e3c39382f 84 (P 0x4a2c) D)]

theorem checkHp1_m45_71_96 : checkKAll (-45) (122) 71 96 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 96)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 96)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 96)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_96 = true := by rfl

def hp1Cert_m45_71_99 : List CertTree :=
[(B 0x736f625d594e45423c39 80 (P 0x4b40) (P 0x72607f7d747161)),(B 0x827b5953 74 (B 0x5d54524e 80 (P 0x55) (P 0x4b)) (B 0 80 (P 0x5b5754524b) (P 0x615a55524b453c))),(B 0x7f5c595047 74 (P 0x4e) (B 0x62615a5755524b4845 84 (P 0x40) (K 0x42))),(P 0x5a585756),(B 0x5750 84 (P 0x5e584f) (P 0x605e58514f)),(B 0x5c82594d41 74 (P 0x5a54524e) (B 0x5a 80 (B 0x5552453c 84 (P 0x544b44) (P 0x534b40)) (B 0x626155524b46453c 77 D (B 0x39 84 (P 0x40) (B 0x42 92 D (K 0)))))),(B 0x4d45423c39 92 D (B 0 95 (P 0x5f5a6e5c4946) (B 0x524946 80 (P 0x55) (P 0x614b))))]

theorem checkHp1_m45_71_99 : checkKAll (-45) (125) 71 99 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 99)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 99)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 99)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_99 = true := by rfl

def hp1Cert_m45_71_102 : List CertTree :=
[(B 0x5d594e3f2d 84 (B 0x8253524a3730 92 (B 0x5f50 77 D (P 0x514f42)) (P 0x4f4640)) (B 0x5344 95 (P 0x3a372f25) (B 0x7e624d3625 92 (P 0x5c52503d28) (B 0x605233 80 (B 0x585534 77 (P 0x51) (P 0x5e)) (B 0x85826f5c46 77 (B 0x5551 96 (P 0x4b) (P 0x48)) (P 0x5e58514f42)))))),(B 0x5d2a 74 (B 0x8e7259564e423f39 80 (P 0x494846453e3c3431) (P 0x27)) (B 0x59514e453f3c39 84 (P 0x4f9355479482564a4844413530) (P 0x56544b4a484442413730))),(B 0x7f5d5c3e3c33 92 (P 0x53503d) (B 0x523d 84 (P 0x76605a5640) (B 0x6d6b5f49 74 (B 0 77 (X 0 LeafCert.inExtraK0) (P 0x51)) (P 0x4e)))),(B 0x42865d52473432312a 74 (P 0x4f4e48) (P 0x4846)),(B 0x5d4d47382f2a 77 (P 0x3e3c37) (B 0x5c4337 74 (P 0x564e413f39) (P 0x55504e413f36))),(B 0x5d3c2a 74 (P 0x2d) (B 0x8747439484594e4d39 95 (P 0x25) (B 0x7362503d 84 (P 0x2b) (P 0x373630)))),(B 0x5d594e 95 (B 0x844d47382f25 96 (P 0x3e3c392a) (B 0x70615c563f2a 84 D (P 0x403630))) (B 0x6225 92 (P 0x3d9d9b9747443f3b32) (B 0x603f28 84 (P 0x4f4037352b) (B 0x312b 80 (P 0x587473726f5c544f3c34) (B 0x3692735854464534 77 (P 0x85615c5143423d3c) (B 0x5e5c53514f4943423a 96 (X 0 LeafCert.inExtraK0) (P 0x48)))))))]

theorem checkHp1_m45_71_102 : checkKAll (-45) (128) 71 102 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 102)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 102)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_102 = true := by rfl

def hp1Cert_m45_71_110 : List CertTree :=
[(B 0x5d322d20 102 (P 0x3f3e3c24) (B 0x4e3f3e33 84 (P 0x44412c29) (B 0x29 99 (P 0x53514d4227) D))),(B 0x4d433e3432 92 (P 0x585349443a) (B 0x3a 102 (P 0x453f30) (B 0x5d 96 (P 0x5c5a4b494536) (B 0x6b5c 80 (P 0x40) (B 0x3c 95 (P 0x7c7062614b46) (B 0x615b58554b4637 84 (P 0x35) (B 0 99 (X 0x33 LeafCert.inExtraK0) D))))))),(B 0x4d49 84 (P 0x4a) (P 0x6d6153)),(B 0x5d4a443e33 96 (P 0x52504d4b48464543413c39352a) (P 0x514d4b36352a)),(B 0x6b5c594d433e3c34 84 (P 0x35) (B 0x5e5149464542 95 (P 0x4037) (B 0x6137 92 (P 0x3a) (B 0 96 D (X 0 LeafCert.inExtraK0)))))]

theorem checkHp1_m45_71_110 : checkKAll (-45) (136) 71 110 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 110)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 110)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 110)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_110 = true := by rfl

def hp1Cert_m45_71_117 : List CertTree :=
[(B 0x5d3f37 77 (P 0x5a54514543423c39) (B 0x43 110 (P 0x8b884d413e) (B 0x3d3a 102 (P 0x6160524e4642) (B 0x42 80 (P 0x65613c) (B 0x7060463c 84 (P 0x40) (P 0x5e54)))))),(P 0x5a54514e4543423f),(B 0x4e3f3d 84 (P 0x4a4440) (B 0x40 99 (P 0x766259) (P 0x5a584f45))),(P 0x574e46),(P 0x5452514e43),(P 0x413f3e3d)]

theorem checkHp1_m45_71_117 : checkKAll (-45) (143) 71 117 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 117)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 117)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 117)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_117 = true := by rfl

def hp1Cert_m45_71_119 : List CertTree :=
[(B 0x5d2b2a29 84 (P 0x4b4a49442c) (B 0x604a35 99 (P 0x5149443b33) (B 0x594433 102 (P 0x4e4930) D))),(B 0x5d433c312e2a29 84 (P 0x4b4a412c) (B 0x4a35 95 (P 0x5e4037) (B 0x5a37 96 (P 0x544b464236) (B 0x4b 92 (P 0x524946) (B 0x6134 102 (P 0x4530) (B 0x885b 99 (X 0x3b33 (LeafCert.neither [29] [(77,[(-51,-1)])] [77] [[(29,1),(47,-1),(57,1),(59,-1),(66,-1),(77,2),(86,-1),(87,-1),(96,1),(107,-1),(116,1)]] 0 1 [(-51,-1)])) D)))))),(P 0x4b),(B 0x59574a43423b3935 80 (P 0x4544403c) (P 0x5a46443d3c)),(B 0x5d433c312e2a29 84 (P 0x4b4a412c) (B 0x5a4a4235 92 (P 0x4f4946443a) (B 0x886134 96 (P 0x4b464436) (B 0x6d5b4d 95 (P 0x4037) (B 0x37 102 (P 0x30) (B 0 99 (X 0x33 LeafCert.inExtraK0) D))))))]

theorem checkHp1_m45_71_119 : checkKAll (-45) (145) 71 119 (Nat.land 0xb04049901124840804800000000000 (rangeMask 71 119)) (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 119)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 119)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_71_119 = true := by rfl

def hp0Cert_m45_71 : List (List CertTree) := [hp1Cert_m45_71_84,hp1Cert_m45_71_92,hp1Cert_m45_71_95,hp1Cert_m45_71_96,hp1Cert_m45_71_99,hp1Cert_m45_71_102,hp1Cert_m45_71_110,hp1Cert_m45_71_117,hp1Cert_m45_71_119]

theorem checkHp0_m45_71 : checkHp0Cert (-45) 0xb04049901124840804800000000000 71 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [74,77,80,84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_71 = true := by
  unfold hp0Cert_m45_71
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_110 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_71_119 ?_
  rfl

def hp1Cert_m45_74_84 : List CertTree :=
[(B 0x62605e5d 80 (P 0x5a) (P 0x58)),(P 0x5a4b473c)]

theorem checkHp1_m45_74_84 : checkKAll (-45) (113) 74 84 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 84)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 84)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 84)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_84 = true := by rfl

def hp1Cert_m45_74_92 : List CertTree :=
[(B 0x625d5654534e4544423b392d 80 (P 0x8e8b887c706d6761524f4340343125) (P 0x888576615e5b55524946433a312825)),(P 0x8b7c7670615f5e585654504e4b46454443403e3d3c3b3734312d2b),(P 0x4140)]

theorem checkHp1_m45_74_92 : checkKAll (-45) (121) 74 92 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 92)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 92)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 92)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_92 = true := by rfl

def hp1Cert_m45_74_95 : List CertTree :=
[(B 0x76625e5753524e4d45424139382f2d 84 (P 0x503229) D),(B 0x5d5a504e4d4b413c38342f2d 77 (P 0x5b49464342403d3731) (P 0x615e5b584f4637312e2b28)),(P 0x5c555451),(B 0x379a857a5e5c58575654524e4d41382f2d 84 (P 0x515029) D)]

theorem checkHp1_m45_74_95 : checkKAll (-45) (124) 74 95 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 95)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 95)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 95)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_95 = true := by rfl

def hp1Cert_m45_74_96 : List CertTree :=
[(B 0x7573726f625d5c4e48453f3c 84 (P 0x51) D),(B 0x70615a54524e 84 (P 0x514f) D),(P 0x51),(B 0x61605a5854524e 84 (P 0x51) D),(B 0x5d5c4e 84 (P 0x5150) D)]

theorem checkHp1_m45_74_96 : checkKAll (-45) (125) 74 96 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 96)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 96)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 96)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_96 = true := by rfl

def hp1Cert_m45_74_99 : List CertTree :=
[(B 0x5d4e42392d 80 (P 0x85847c75726f6c6a6764625c5a574b48473e3127) (B 0x52827862452e27 84 (P 0x3a938476727061605950443f30) (P 0x5b55545150463f3730))),(P 0x5c57555451473c34312d),(B 0x57807673716261605d5953514e4a44403f363534302d 77 D (K 0x4637)),(B 0x62615d4e36342d 77 (P 0x3e3d3937332e) (P 0x44423f33)),(B 0x5d514e4d42413f 77 D (P 0x7a6e6b5c)),(B 0x5d4e4d48423c392d2a 80 (P 0x518886828162615652504b4746312e) (P 0x4b27))]

theorem checkHp1_m45_74_99 : checkKAll (-45) (128) 74 99 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 99)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 99)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 99)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_99 = true := by rfl

def hp1Cert_m45_74_102 : List CertTree :=
[(B 0x4e423f39302d 92 (P 0x978584817c726256545251474645433b) (B 0x5352 84 (B 0x6057513332 95 (P 0x624d49) (P 0x624946)) (B 0x7e5e5756514a4443 95 (P 0x4d28) (B 0x6160544946362b 96 (B 0x2a 80 (P 0x5b) (P 0x45)) (B 0x48 80 (P 0x27) (P 0x3a37)))))),(B 0x5a564e4b403c 77 (P 0x57484342) (B 0x834543 95 (P 0x615041) (B 0x625546 84 (P 0x5957) (B 0 92 (P 0x5351) (K 0x615f4f49))))),(B 0x605953504e4a4135322d 77 D (P 0x51)),(B 0x5385814e473b322d 77 (P 0x525043) (B 0x5a867164625e585751504948 80 (P 0x3d) (K 0))),(B 0x3f914e4d47382f2d 80 (P 0x2e) (B 0x705c5a564b46 77 (P 0x57543936) (B 0x5444424136 84 (P 0x5f50) (B 0x50 92 (P 0x5149) (K 0x49))))),(B 0x8c564e4d4b403c 77 (P 0x5748) (B 0 95 (B 0x5a70625c46 92 (P 0x57) (B 0 84 (P 0x514f) (K 0x4f49))) (B 0x5a46 84 (P 0x706a615f5e59) (B 0x4f 92 (P 0x555351) (K 0x615f5b49))))),(B 0x736f6c5d4e47423f34302d 92 (P 0x978472616054514644) (B 0 84 (P 0x7d676261605f575351504441403332) (B 0x6766626160575351443933 95 (P 0x28) (B 0x542b 80 (B 0 96 (P 0x4527) (X 0x4837 LeafCert.inExtraK0)) (P 0x583a)))))]

theorem checkHp1_m45_74_102 : checkKAll (-45) (131) 74 102 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 102)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 102)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_102 = true := by rfl

def hp1Cert_m45_74_110 : List CertTree :=
[(B 0x433e 95 D (B 0x46 92 D (B 0 84 (B 0x605d59574441 99 D (P 0x50)) (P 0x6762615c544f4e494441)))),(B 0x403e 95 (B 0x5d554d4b494641 99 (P 0x45) (P 0x5e)) (B 0x46 84 (P 0x615c54524e4a4441) (B 0x4441 92 (P 0x52514f4e49) (P 0x706d625a4f49)))),(B 0x605d594e44 99 D (P 0x51)),(P 0x6b5e5d5c5958514e4d464544423f3e37),(B 0x56524e40 95 (P 0x53) (B 0x46 99 (P 0x5142) (B 0x62 84 (P 0x5041) (B 0x41 92 (P 0x5149) (B 0x49 96 (K 0x4d45) (K 0x4d45))))))]

theorem checkHp1_m45_74_110 : checkKAll (-45) (139) 74 110 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 110)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 110)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 110)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_110 = true := by rfl

def hp1Cert_m45_74_116 : List CertTree :=
[(B 0x5d433b38342d2c 84 (P 0x413f32) (B 0 102 (B 0x56524e473f36 92 D (B 0x5849 95 D (B 0 99 (B 0 96 (B 0x4d 80 (B 0 110 (P 0x3d) (X 0 LeafCert.inExtraK0)) (P 0x40)) (P 0x504d)) (P 0x48)))) (B 0x564e473f36 99 (P 0x4839) D))),(B 0x473e3c2c2b28 96 (P 0x564d4935) (P 0x614d4943)),(B 0x4e47443b36 99 (P 0x48) (B 0x38 92 (P 0x605752403f31) (B 0x5752453f3731 80 (B 0x53 95 D (B 0 96 (K 0) (P 0x4b))) (P 0x5346)))),(B 0x5d3e2c2b28 96 (P 0x544d494739) (P 0x614d494743))]

theorem checkHp1_m45_74_116 : checkKAll (-45) (145) 74 116 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 116)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 116)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 116)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_116 = true := by rfl

def hp1Cert_m45_74_117 : List CertTree :=
[(P 0x605d57544b484543423f),(B 0x4b403f2e2d2b 84 (P 0x615d594a) (B 0 92 (P 0x5e7c7656) (B 0 99 (P 0x51504f49) (P 0x61765f5d51)))),(P 0x53504f4b4a49464441),(P 0x4138),(P 0x4138),(P 0x504b443f),(P 0x62565552514e473f),(B 0x4d4b44413f3e 84 (P 0x5049) (B 0x49 102 (P 0x4e) (P 0x62))),(B 0x473f3e3b38 77 (P 0x484239) (B 0x3a 84 (P 0x4f4a4941) (B 0x40 102 (P 0x5552514e) (B 0x7c60 99 (P 0x5f59) D))))]

theorem checkHp1_m45_74_117 : checkKAll (-45) (146) 74 117 (Nat.land 0xb04049901124840804800000000000 (rangeMask 74 117)) (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 117)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 74) (Nat.shiftLeft 1 117)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_74_117 = true := by rfl

def hp0Cert_m45_74 : List (List CertTree) := [hp1Cert_m45_74_84,hp1Cert_m45_74_92,hp1Cert_m45_74_95,hp1Cert_m45_74_96,hp1Cert_m45_74_99,hp1Cert_m45_74_102,hp1Cert_m45_74_110,hp1Cert_m45_74_116,hp1Cert_m45_74_117]

theorem checkHp0_m45_74 : checkHp0Cert (-45) 0xb04049901124840804800000000000 74 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [77,80,84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_74 = true := by
  unfold hp0Cert_m45_74
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_74_117 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  rfl

def hp1Cert_m45_77_84 : List CertTree :=
[(P 0x5c553e34)]

theorem checkHp1_m45_77_84 : checkKAll (-45) (116) 77 84 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 84)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 84)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_84 = true := by rfl

def hp1Cert_m45_77_92 : List CertTree :=
[(B 0x8e86736d6762615b5a555453504f4948464544433e3d3b39312b28 84 (P 0x29) D),(X 0x58575653525133 (LeafCert.neither [50,44] [(59,[(-26,-1)])] [50,44] [[(50,1),(57,1),(59,1),(65,1),(66,1),(74,1)],[(44,1),(51,1),(59,1),(65,1),(72,1),(80,1)]] 0x101020808100000000000 1 [(-26,3)]))]

theorem checkHp1_m45_77_92 : checkKAll (-45) (124) 77 92 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 92)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 92)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 92)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_92 = true := by rfl

def hp1Cert_m45_77_95 : List CertTree :=
[(P 0x3a393834312f2e2b),(P 0x545251),(P 0x9a8b766f61605a57555453524d464341403d3938342f2e)]

theorem checkHp1_m45_77_95 : checkKAll (-45) (127) 77 95 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 95)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 95)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 95)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_95 = true := by rfl

def hp1Cert_m45_77_96 : List CertTree :=
[(P 0x6a62736d65615a555134312a),(P 0x5b5958575654525132302e),(B 0x3d975c48413e3c38362f2a 84 (P 0x7060595451502c) D)]

theorem checkHp1_m45_77_96 : checkKAll (-45) (128) 77 96 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 96)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 96)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 96)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_96 = true := by rfl

def hp1Cert_m45_77_99 : List CertTree :=
[(P 0x88847c6d5e53827573716c5d5c5b5a574f4b484745403e393130),(B 0x499285766059565044433f3a3935343230 80 (P 0x5251) (X 0x6d5e4845 (LeafCert.neither [50,51,14] [(66,[(-55,1),(-40,-1)]),(44,[(-55,1)])] [50,51,14] [[(50,1),(57,1),(59,1),(66,1),(72,1),(81,1)],[(44,1),(51,1),(65,1),(66,1),(72,1),(87,1)],[(14,1),(21,1),(29,-1),(44,1),(65,1),(66,1),(72,1),(80,-1),(95,1),(117,1)]] 0x201040a04000000000000 1 [(-55,-2),(-40,4)]))),(B 0x5f5e847675605d56534443423f39343230 80 (P 0x5251) (X 0 (LeafCert.neither [59,50] [(44,[(-40,-1)])] [59,50] [[(44,1),(59,1),(65,1),(66,1),(80,1),(87,1)],[(44,-1),(50,1),(66,-1),(72,1),(74,1),(80,-1),(81,1),(87,-1)]] 0x205020804000000000000 1 [(-40,-3)]))),(P 0x61605c58807c705d53514d4643424138),(B 0x7d5d524b3e39373633302a 95 (P 0x46) (P 0x55))]

theorem checkHp1_m45_77_99 : checkKAll (-45) (131) 77 99 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 99)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 99)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_99 = true := by rfl

def hp1Cert_m45_77_102 : List CertTree :=
[(B 0x6f5d524e464543423f 92 D (B 0x62615851 84 (P 0x5f57) (P 0x5e57))),(P 0x625552504f4e32302d),(B 0x53814e47433f3b30 80 D (B 0x62605f5e55524f4845 84 D (K 0x42))),(B 0x6b5c564e474643423f383736302d 80 D (P 0x625b54504f444139)),(B 0x4e3c 80 (P 0x4b) (B 0x615d5552 92 D (P 0x51))),(B 0x5d53524e464543423f 96 (P 0x4b48) (P 0x615548))]

theorem checkHp1_m45_77_102 : checkKAll (-45) (134) 77 102 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 102)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 102)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 102)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_102 = true := by rfl

def hp1Cert_m45_77_110 : List CertTree :=
[(B 0x88444039322e29 95 (P 0x7c74706d6a625e57534f4d4b41) (B 0 96 (P 0x5c524d4b464336) (B 0x625f4d4b43 92 (P 0x34) (B 0x61554f3a 84 (P 0x413e2c) (P 0x5e58544137))))),(B 0x59464443 95 D (P 0x5e5c557c787454)),(P 0x605e5d5c55514d4946454443423e3b3a3932),(B 0x7672564643 92 D (P 0x51))]

theorem checkHp1_m45_77_110 : checkKAll (-45) (142) 77 110 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 110)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 110)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 110)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_110 = true := by rfl

def hp1Cert_m45_77_116 : List CertTree :=
[(B 0x56514f4743403e3b3a39 99 (P 0x33) D),(B 0x5d47403d3b39 95 (P 0x3734) (P 0x5754483734)),(B 0x3e2e2c 99 (P 0x33) (B 0x3938 96 (P 0x3c) (B 0x4d43 102 (P 0x3630) (B 0x625c473b30 84 (P 0x29) D))))]

theorem checkHp1_m45_77_116 : checkKAll (-45) (148) 77 116 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 116)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 116)) (peelOutside (148) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 116)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_116 = true := by rfl

def hp1Cert_m45_77_117 : List CertTree :=
[(B 0x884b403936313028 96 (B 0x4843 110 (P 0x8b625f4d44) (P 0x6f624d3a)) (P 0x7065615c5a524843)),(B 0x604f4b4a4844413d3a39 92 (B 0x5e5150 99 (P 0x58) (P 0x5f57)) (P 0x5150)),(B 0x4e4b483f 96 (P 0x524f45433e) (P 0x817c74725e57564543)),(P 0x574f4e4b484641),(B 0x4e4b4845 84 D (P 0x56504d)),(B 0x59574f4e4b484641 96 (P 0x43) (P 0x45)),(P 0x81807f72605d4e4b483f),(P 0x3e3d3a39)]

theorem checkHp1_m45_77_117 : checkKAll (-45) (149) 77 117 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 117)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 117)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 117)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_117 = true := by rfl

def hp1Cert_m45_77_119 : List CertTree :=
[(B 0x4b433b393834 110 (P 0x37) (B 0x3a 92 D (B 0x523d 96 (P 0x41) (B 0x615a 95 (P 0x40) (P 0x55))))),(B 0x4a48433a39 102 (P 0x51504e493f) (B 0 80 (P 0x6a61605f5c473b38) (B 0x3b38 95 (P 0x51504f4940) (B 0 96 (P 0x56545049) (B 0 110 (P 0x4637) (B 0 92 (B 0x6160503d 99 (K 0x4442) (K 0x4442)) (B 0x605f52503d 99 (K 0x4442) (K 0x4442)))))))),(B 0x4a433a35 96 (P 0x413c38) (B 0x38 80 (P 0x494845) (B 0x7256 95 (P 0x40) (B 0x73615e403d 102 (P 0x3f) (B 0 99 (K 0x4442) D))))),(P 0x3c3a),(B 0x5d57514a49484443423d3b3a 80 (P 0x45) (K 0x60)),(B 0x594a433a3530 96 (P 0x3c38) (B 0x5e5c4d38 99 (P 0x515046443b39) (B 0x523b39 102 (P 0x36) D))),(B 0x433b393834 110 (B 0x594a3a 96 (P 0x4b) (B 0x615e5c786252 92 D (P 0x4f))) (P 0x37)),(B 0x3936 116 (B 0x483b3a3834 80 (P 0x33) (P 0x31)) (B 0x3b38 102 (P 0x47) (B 0 96 (B 0x825648 84 (P 0x35) (P 0x41)) (P 0x564b4843))))]

theorem checkHp1_m45_77_119 : checkKAll (-45) (151) 77 119 (Nat.land 0xb04049901124840804800000000000 (rangeMask 77 119)) (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 119)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 119)) (shiftMask (Nat.lor (Nat.shiftLeft 1 77) (Nat.shiftLeft 1 119)) (-45))))) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) hp1Cert_m45_77_119 = true := by rfl

def hp0Cert_m45_77 : List (List CertTree) := [hp1Cert_m45_77_84,hp1Cert_m45_77_92,hp1Cert_m45_77_95,hp1Cert_m45_77_96,hp1Cert_m45_77_99,hp1Cert_m45_77_102,hp1Cert_m45_77_110,hp1Cert_m45_77_116,hp1Cert_m45_77_117,hp1Cert_m45_77_119]

theorem checkHp0_m45_77 : checkHp0Cert (-45) 0xb04049901124840804800000000000 77 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [80,84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_77 = true := by
  unfold hp0Cert_m45_77
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m45_77_119 ?_
  rfl

def hp0Cert_m45_80 : List (List CertTree) :=
[[],[(P 0x575655543633)],[(P 0x4341403c3a3834312f2e2b)],[(P 0x5756555453523f3d39),(B 0x625b5a53504f4b4847454140393836312f2e2a 84 (P 0x4a) D)],[(P 0x5c5a57555453524f4b3e3c3736343130),(P 0x846d6c5e5d5c5b5a5752504f4b48443f3c343130),(P 0x4d4b2f),(B 0x5d524d4b4846454239 92 (P 0x5b585754) (P 0x5f5a575551))],[(P 0x6e61605958524e4a),(P 0x535251504f4e4b4946453f),(P 0x41403c),(B 0x524e3e39333130 92 (P 0x514f) (B 0x7061604f 95 D (K 0x54)))],[(B 0x594a3e3c3a2c2b 96 (B 0x524d4b3533 95 (B 0x71615f55454140 92 D (P 0x3f37)) (P 0x765584805f5c5a5440)) (P 0x57524d4b46444341403d3533)),(P 0x3b),(B 0x53524e46 95 D (P 0x54))],[(B 0x4b3e3c37 96 (P 0x4135) (B 0x78706d5f5c5a524f45 95 D (P 0x615b46))),(P 0x615e5c5b524d4b473a),(P 0x5f5d524e4b47403f3d3c3b37),(B 0x3e3c3b38 96 (P 0x504d4b4741) (B 0x5a4d4b 95 (P 0x615e55) (P 0x5b6d69615e554640)))],[(B 0x594b4a403d3c 96 D (P 0x5c5a52)),(P 0x6b5d595857504f4e4b),(P 0x41403d3c),(B 0x4f4e4b47 96 (P 0x56) (P 0x5a))],[(B 0x4b4a433c3b38 102 (P 0x42) (P 0x5c5a)),(P 0x584b4a),(P 0x615e5a4f4b4a49464340),(P 0x59504b4a494645),(B 0x4b4a 92 (P 0x6d5b49) (P 0x5b5849)),(B 0x433c3b383433 84 (P 0x41373532) (B 0x4a35 110 (P 0x614b46454437) (B 0x615a4b37 95 (P 0x40) (P 0x6d5e595246)))),(B 0x4b3c36 116 (P 0x34) (B 0x3b38 92 D (B 0x3f3d 96 (P 0x41) (B 0x43 102 (P 0x47) (P 0x56)))))]]

theorem checkHp0_m45_80 : checkHp0Cert (-45) 0xb04049901124840804800000000000 80 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [84,92,95,96,99,102,110,116,117,119] hp0Cert_m45_80 = true := by rfl

def hp0Cert_m45_84 : List (List CertTree) :=
[[],[(P 0x605f5c5b595856553f3d)],[(P 0x575654),(B 0x615c5a59565452 92 (P 0x5753) (P 0x5b53))],[(X 0x6d5e595756534f4a4948424140393736353433 (LeafCert.neither [57,51,21] [(66,[(-41,-1),(-26,1)]),(59,[(-41,-1)])] [57,51,21] [[(57,1),(65,1),(66,1),(72,1),(74,1),(81,1)],[(51,1),(59,1),(66,1),(72,1),(80,1),(87,1)],[(21,1),(29,1),(44,-1),(59,1),(66,1),(72,1),(80,1),(95,-1),(110,1),(117,1)]] 0x205060200000000000000 1 [(-41,2),(-26,-4)])),(P 0x5a5958)],[(P 0x5f59565554),(B 0x61595655 92 (P 0x51) (P 0x5853))],[(P 0x514a),(P 0x5a5955),(B 0x564f8e8059524d4b4a433a39 95 D (P 0x5c5850)),(P 0x695f725e5955),(B 0x726056524a 99 D (P 0x58))],[(P 0x51504847)],[(P 0x605e5653504f4b4a454140),(P 0x5b51504f4e4b4a49),(P 0x5551504f4e4b4a49)],[(B 0x574a4843 96 D (B 0x5041 110 (P 0x3e) (B 0x524f 95 (P 0x40) (B 0x61 102 (P 0x46) (B 0 99 (K 0x4944) (K 0x4944)))))),(B 0x5a54524b4a43 99 (P 0x58) (P 0x53)),(P 0x52),(B 0x67625d5853504f4a 102 (P 0x46) (K 0)),(B 0x4a433b 99 D (B 0x59 102 D (B 0x47 95 (P 0x625a554d4b) (B 0x625540 96 D (P 0x6761524d))))),(B 0x594a453b3a 95 (P 0x42) (B 0x4b 92 (P 0x5a483d) (P 0x5a54403d)))]]

theorem checkHp0_m45_84 : checkHp0Cert (-45) 0xb04049901124840804800000000000 84 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [92,95,96,99,102,110,116,117,119] hp0Cert_m45_84 = true := by rfl

def hp0Cert_m45_92 : List (List CertTree) :=
[[(P 0x5c3837),(P 0x5c3837)],[(P 0x8785845e5d5b5a5857555452514e4948474644423f36),(P 0x855e5d5b5a5857555452514e494847464544423f3d3b36)],[(P 0x5e5b5857),(P 0x4b46),(P 0x565553514d494846)],[(P 0x5e57),(P 0x57),(P 0x42403e3d3a),(P 0x5352514f4d49484746403f3d),(P 0x4341403e3d)],[(P 0x5e57504e4b48464542403f),(P 0x57),(P 0x5f5e58575452504b48),(P 0x5b53524e4b),(P 0x4d4b48),(P 0x5a57)],[(P 0x4b4a433f3a),(B 0x6f5f595751504a4948433f 110 (P 0x46) (B 0x4f 95 (P 0x54) (B 0 102 (P 0x47) (K 0)))),(P 0x57),(B 0x57514f4a494846443f 102 (P 0x533e) D),(B 0x4b4845 102 (P 0x4e49) (B 0x5a5349 96 (P 0x41) (P 0x56)))]]

theorem checkHp0_m45_92 : checkHp0Cert (-45) 0xb04049901124840804800000000000 92 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [95,96,99,102,110,116,117,119] hp0Cert_m45_92 = true := by rfl

def hp0Cert_m45_95 : List (List CertTree) :=
[[(P 0x38)],[(B 0x616a5c5638 99 (X 0x5e57 LeafCert.inExtraK0) (K 0x625e5d)),(P 0x61605f)],[(P 0x3f)],[(P 0x5a),(P 0x45403d),(P 0x5a504f4e4d4b474642403d),(P 0x5e5b5a)],[(P 0x5a56),(P 0x5351),(P 0x6261),(P 0x5a56)],[(P 0x5a5554),(P 0x4e4b4a49),(B 0x5a544b4a4342 110 (P 0x5b55) (B 0x73615b4f 102 (P 0x4e47) (P 0x5547)))]]

theorem checkHp0_m45_95 : checkHp0Cert (-45) 0xb04049901124840804800000000000 95 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [96,99,102,110,116,117,119] hp0Cert_m45_95 = true := by rfl

def hp0Cert_m45_96 : List (List CertTree) :=
[[],[(B 0x5f5c59524b4846444341 102 (P 0x5b5653) (P 0x61605e5553)),(K 0x62615d5c58563f)],[(B 0x605f595852504643 102 (B 0x56 110 (P 0x53) (X 0 LeafCert.inExtraK0)) (P 0x6156554d47))],[(P 0x5b),(P 0x5a)],[(P 0x7c605a544a43),(P 0x4643)]]

theorem checkHp0_m45_96 : checkHp0Cert (-45) 0xb04049901124840804800000000000 96 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [99,102,110,116,117,119] hp0Cert_m45_96 = true := by rfl

def hp0Cert_m45_99 : List (List CertTree) :=
[[],[(P 0x5f5c423e)],[(P 0x5d5c595653),(P 0x5a5958564340)],[],[(P 0x5f5c595653),(P 0x5951504d4a46),(P 0x5553),(B 0x595453504b3f 110 (P 0x4d) (P 0x58514f))]]

theorem checkHp0_m45_99 : checkHp0Cert (-45) 0xb04049901124840804800000000000 99 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [102,110,116,117,119] hp0Cert_m45_99 = true := by rfl

def hp0Cert_m45_102 : List (List CertTree) :=
[[],[(P 0x5d58565553524f)],[],[(B 0x6260595655534a49 110 (P 0x5b58) (P 0x5e584f))]]

theorem checkHp0_m45_102 : checkHp0Cert (-45) 0xb04049901124840804800000000000 102 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [110,116,117,119] hp0Cert_m45_102 = true := by rfl

def hp0Cert_m45_110 : List (List CertTree) :=
[]

theorem checkHp0_m45_110 : checkHp0Cert (-45) 0xb04049901124840804800000000000 110 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [116,117,119] hp0Cert_m45_110 = true := by rfl

def hp0Cert_m45_116 : List (List CertTree) :=
[]

theorem checkHp0_m45_116 : checkHp0Cert (-45) 0xb04049901124840804800000000000 116 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [117,119] hp0Cert_m45_116 = true := by rfl

def hp0Cert_m45_117 : List (List CertTree) :=
[]

theorem checkHp0_m45_117 : checkHp0Cert (-45) 0xb04049901124840804800000000000 117 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [119] hp0Cert_m45_117 = true := by rfl

def hp0Cert_m45_119 : List (List CertTree) :=
[]

theorem checkHp0_m45_119 : checkHp0Cert (-45) 0xb04049901124840804800000000000 119 (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) [] hp0Cert_m45_119 = true := by rfl

def treeCert_m45 : List (List (List CertTree)) := [hp0Cert_m45_47,hp0Cert_m45_50,hp0Cert_m45_59,hp0Cert_m45_66,hp0Cert_m45_71,hp0Cert_m45_74,hp0Cert_m45_77,hp0Cert_m45_80,hp0Cert_m45_84,hp0Cert_m45_92,hp0Cert_m45_95,hp0Cert_m45_96,hp0Cert_m45_99,hp0Cert_m45_102,hp0Cert_m45_110,hp0Cert_m45_116,hp0Cert_m45_117,hp0Cert_m45_119]

theorem checkTree_m45 : checkForSCert (-45) (inExtraK0 (-45)) (inExtra (-45)) (inLoss (-45)) treeCert_m45 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-45 : Int))) = 0xb04049901124840804800000000000 := by rfl
  have hA : (Nat.land 0xb04049901124840804800000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0xb04049901124840804800000000000 = [47,50,59,66,71,74,77,80,84,92,95,96,99,102,110,116,117,119] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m45
  refine checkForSCertLoop_cons checkHp0_m45_47 ?_
  refine checkForSCertLoop_cons checkHp0_m45_50 ?_
  refine checkForSCertLoop_cons checkHp0_m45_59 ?_
  refine checkForSCertLoop_cons checkHp0_m45_66 ?_
  refine checkForSCertLoop_cons checkHp0_m45_71 ?_
  refine checkForSCertLoop_cons checkHp0_m45_74 ?_
  refine checkForSCertLoop_cons checkHp0_m45_77 ?_
  refine checkForSCertLoop_cons checkHp0_m45_80 ?_
  refine checkForSCertLoop_cons checkHp0_m45_84 ?_
  refine checkForSCertLoop_cons checkHp0_m45_92 ?_
  refine checkForSCertLoop_cons checkHp0_m45_95 ?_
  refine checkForSCertLoop_cons checkHp0_m45_96 ?_
  refine checkForSCertLoop_cons checkHp0_m45_99 ?_
  refine checkForSCertLoop_cons checkHp0_m45_102 ?_
  refine checkForSCertLoop_cons checkHp0_m45_110 ?_
  refine checkForSCertLoop_cons checkHp0_m45_116 ?_
  refine checkForSCertLoop_cons checkHp0_m45_117 ?_
  refine checkForSCertLoop_cons checkHp0_m45_119 ?_
  rfl

def hp0Cert_m43_54 : List (List CertTree) :=
[[],[(P 0x76736763615b5855524f4b494645433d3a37),(P 0x635e5d5857555452)],[(B 0x615e3c3a37342e28 60 (P 0x575554524c494543403f3d2a) D),(B 0x5b7e7857555452484543403f 72 D (P 0x4b))],[(B 0x826152463d3a37363431 60 (P 0x5a574333) (P 0x5a5843424033)),(P 0x815e5754524845433d3936343130),(K 0x6058555452514c4b4645433f3d37),(B 0x55816f615d5b524b433d3c3734 72 (P 0x36) (P 0x4542))],[(P 0x6158555246433f3d3c3a3734302e2d2b28),(P 0x4b4543423f),(B 0x5d524c433d3c34302e2d 72 (P 0x45362b) (B 0x6046 87 (P 0x453a) (P 0x54494237)))],[(B 0x3496613d362725241e1b 60 (P 0x5755524c4946433a372b28211f) (P 0x5a58554c4945433a37332b28211c)),(B 0x84615248392e2a2825 57 (P 0x313024) (B 0x3d30 87 (P 0x9357554f423c) (B 0x423c 102 (B 0x5e33 72 (P 0x5d574b46402d) (P 0x4c4b4640342d)) (B 0x5e33 72 (P 0x4c4b46402d) (P 0x635d514b40))))),(B 0x61524843342e25 57 (P 0x4b4946453f3a36332b) (B 0x8d7c766360544c46453f36 87 D (K 0x3c))),(B 0x61524843342e25 57 (P 0x4b4946453f3a36332b) (B 0x7c6358544c4645423f3633 87 D (K 0x3c))),(B 0xa391613d2725221e1b 60 (P 0x57554c4945433a3937342e2b281c) (P 0x5b524c48433c3433302e2d21))]]

theorem checkHp0_m43_54 : checkHp0Cert (-43) 0x1200040008001001240000000000000 54 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [57,60,72,87,102,117,120] hp0Cert_m43_54 = true := by rfl

def hp0Cert_m43_57 : List (List CertTree) :=
[[],[(P 0x5e5d5b585755)],[(P 0x5b5a5752484543423f3d3c)],[(P 0x5a58544948464543403d3a393736342e2d),(X 0x5a514942403f3d3c3a3736333130 (LeafCert.inExtraNotLoss 0 3 [(-52,-7),(-51,4),(-37,-1),(-36,-8),(-22,2)])),(X 0x5a514f4942403f3d3a3736333130 (LeafCert.inExtraNotLoss 0x80010004000c000000200000 2 [(-52,3),(-51,-3),(-37,-1)]))],[(P 0x5a5857544f4c4845403d39373633312e2b2a282724221f1e),(B 0x6f60514c403f3331302d2b 87 (X 0x37 (LeafCert.inExtraNotLoss 0x400080030004000c000000200000 1 [(-67,2),(-37,-1),(-22,2)])) (X 0x5437 (LeafCert.inExtraNotLoss 0x4000800200040004000000200000 1 [(-67,2),(-51,-1),(-36,1),(-22,3)])))],[(P 0x5a58554c494643403d3a373634312e2b282724),(B 0x615243403d3c34312d28 60 (P 0x51423f) (B 0x2b 102 (P 0x3a3624) (B 0x3f24 87 (P 0x54493330) (P 0x585546423330)))),(B 0x5d55514643403d3c373431 60 (P 0x3f) (P 0x4942)),(B 0x8861524b43403d3734312d28 60 (P 0x45) (P 0x46362b)),(P 0x5d5451429a9794918b5a524c434034312b282724)]]

theorem checkHp0_m43_57 : checkHp0Cert (-43) 0x1200040008001001240000000000000 57 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [60,72,87,102,117,120] hp0Cert_m43_57 = true := by rfl

def hp0Cert_m43_60 : List (List CertTree) :=
[[],[(P 0x57)],[(P 0x63605e5b57544c4b48464543403d3a393634312e2d2b2a28),(P 0x54514c3c3a3936343331)],[(P 0x57544f4845433f3d39),(P 0x48),(P 0x60544c4b484543423d3937363433)],[(B 0x43393734302e2d 87 (P 0x5854514b423c33) (B 0x88817c58514f42403c3a 102 (P 0x31) (K 0))),(P 0x5b554f4b4943403c),(B 0x945554514c4b4645433934302e2d2b2a 87 (P 0x58423731) (P 0x403a3731)),(P 0x54514b4543423d3c3927)]]

theorem checkHp0_m43_60 : checkHp0Cert (-43) 0x1200040008001001240000000000000 60 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [72,87,102,117,120] hp0Cert_m43_60 = true := by rfl

def hp0Cert_m43_72 : List (List CertTree) :=
[[],[(X 0x636058514b403f3d (LeafCert.inExtraNotLoss 0x180030000000c000000000000 1 [(-52,1)]))],[(P 0x90817e6f5d5b52514b4843403c3634),(K 0x52514c4b49484645434240373634),(P 0x5d5b8b8a888278765a57524843363433302d2b2824)]]

theorem checkHp0_m43_72 : checkHp0Cert (-43) 0x1200040008001001240000000000000 72 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [87,102,117,120] hp0Cert_m43_72 = true := by rfl

def hp0Cert_m43_87 : List (List CertTree) :=
[[],[],[(P 0x5552514f4c4b48),(P 0x5b52514f4c484543423f3d3c)]]

theorem checkHp0_m43_87 : checkHp0Cert (-43) 0x1200040008001001240000000000000 87 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [102,117,120] hp0Cert_m43_87 = true := by rfl

def hp0Cert_m43_102 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m43_102 : checkHp0Cert (-43) 0x1200040008001001240000000000000 102 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [117,120] hp0Cert_m43_102 = true := by rfl

def hp0Cert_m43_117 : List (List CertTree) :=
[[]]

theorem checkHp0_m43_117 : checkHp0Cert (-43) 0x1200040008001001240000000000000 117 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [120] hp0Cert_m43_117 = true := by rfl

def hp0Cert_m43_120 : List (List CertTree) :=
[]

theorem checkHp0_m43_120 : checkHp0Cert (-43) 0x1200040008001001240000000000000 120 (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) [] hp0Cert_m43_120 = true := by rfl

def treeCert_m43 : List (List (List CertTree)) := [hp0Cert_m43_54,hp0Cert_m43_57,hp0Cert_m43_60,hp0Cert_m43_72,hp0Cert_m43_87,hp0Cert_m43_102,hp0Cert_m43_117,hp0Cert_m43_120]

theorem checkTree_m43 : checkForSCert (-43) (inExtraK0 (-43)) (inExtra (-43)) (inLoss (-43)) treeCert_m43 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-43 : Int))) = 0x1200040008001001240000000000000 := by rfl
  have hA : (Nat.land 0x1200040008001001240000000000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200040008001001240000000000000 = [54,57,60,72,87,102,117,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m43
  refine checkForSCertLoop_cons checkHp0_m43_54 ?_
  refine checkForSCertLoop_cons checkHp0_m43_57 ?_
  refine checkForSCertLoop_cons checkHp0_m43_60 ?_
  refine checkForSCertLoop_cons checkHp0_m43_72 ?_
  refine checkForSCertLoop_cons checkHp0_m43_87 ?_
  refine checkForSCertLoop_cons checkHp0_m43_102 ?_
  refine checkForSCertLoop_cons checkHp0_m43_117 ?_
  refine checkForSCertLoop_cons checkHp0_m43_120 ?_
  rfl

end Gk04
