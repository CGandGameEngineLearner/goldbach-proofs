import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m6_11_60 : List CertTree :=
[(P 0x605e5d5b)]

theorem checkHp1_m6_11_60 : checkKAll (-6) (65) 11 60 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 60)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_60 = true := by rfl

def hp1Cert_m6_11_65 : List CertTree :=
[(P 0x5f58)]

theorem checkHp1_m6_11_65 : checkKAll (-6) (70) 11 65 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 65)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (peelOutside (70) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 65)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_65 = true := by rfl

def hp1Cert_m6_11_71 : List CertTree :=
[(P 0x59)]

theorem checkHp1_m6_11_71 : checkKAll (-6) (76) 11 71 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 71)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_71 = true := by rfl

def hp1Cert_m6_11_72 : List CertTree :=
[(P 0x58),(P 0x5d585654),(P 0x6558545251504f4e)]

theorem checkHp1_m6_11_72 : checkKAll (-6) (77) 11 72 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 72)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_72 = true := by rfl

def hp1Cert_m6_11_77 : List CertTree :=
[(B 0x6b53524f4c4a4845413d3c 60 (P 0x3f) D)]

theorem checkHp1_m6_11_77 : checkKAll (-6) (82) 11 77 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 77)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_77 = true := by rfl

def hp1Cert_m6_11_80 : List CertTree :=
[(P 0x5c5b58575250),(P 0x615c5b585250494847),(P 0x6d5552504f),(P 0x5c5554504f),(B 0xa05e5c504f494847 35 D (P 0x5b))]

theorem checkHp1_m6_11_80 : checkKAll (-6) (85) 11 80 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 80)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_80 = true := by rfl

def hp1Cert_m6_11_86 : List CertTree :=
[(P 0x7061564f4a48),(P 0x70554f),(P 0x564f4c),(B 0x564f4a48 35 D (P 0x67644c49)),(B 0x6d564a484541 60 (P 0x4e4b) D),(P 0x56514f),(B 0x6d5e564a484645434140 60 (P 0x4e) D)]

theorem checkHp1_m6_11_86 : checkKAll (-6) (91) 11 86 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 86)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_86 = true := by rfl

def hp1Cert_m6_11_87 : List CertTree :=
[(P 0x54514e),(P 0x51),(P 0x74554f4e),(P 0x51),(P 0x6b625c4e494845),(P 0x655c564e4948454342403f)]

theorem checkHp1_m6_11_87 : checkKAll (-6) (92) 11 87 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 87)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 87)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_87 = true := by rfl

def hp1Cert_m6_11_92 : List CertTree :=
[(B 0x61524b48454443403d3c3b36 60 (P 0x4e4c3f) D),(B 0x704b4845443d3c3b 32 D (P 0x4f4c43)),(P 0x8b6d67524c4b484544403d3c3b),(B 0x6d524f4b48454443403d3c3b3a36 35 (P 0x5837) (P 0x676137)),(P 0x50),(B 0x4f484544403c3b3632 60 (P 0x4e4c4b3f) D),(B 0x4845443c3b3632312d 60 (B 0x6fa08f807f746e69685a5750 35 (P 0x58) (P 0x37)) D),(P 0x5f5d504948454442403d)]

theorem checkHp1_m6_11_92 : checkKAll (-6) (97) 11 92 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 92)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_92 = true := by rfl

def hp1Cert_m6_11_102 : List CertTree :=
[(B 0x755a4b484543423f 60 (P 0x59) (P 0x52)),(B 0x4e48403d373631 71 (P 0x69655d5855503a342e) (B 0x9d7434 72 (P 0xa0645d5133) (P 0x946f6a6354a75d4c33))),(P 0x4948453d),(P 0x4e484543),(P 0x4b4645),(P 0x5f5655524f4d4b4845),(P 0x51504f4e4c4b4847453a36),(B 0x4e48453d3736 71 (P 0x70635e504f4c4b473a34) (P 0x645134)),(P 0x897d746e6558534f4e4c4845413d36343130),(B 0x625c4847 35 (P 0x4e45) (P 0x4e45)),(B 0x5c564843413f 57 (P 0x5a) (P 0x746b)),(B 0x483736313028 60 (P 0x856f69683f) (B 0xac693f 77 (P 0x57534f2e) (B 0x574f2e 35 (P 0x675e5d4e46452d) (B 0x5e4e3d2d 80 (P 0x7162462b) (P 0x615d555446a74c))))),(P 0x6e554eafa39c66564844403b363130282721)]

theorem checkHp1_m6_11_102 : checkKAll (-6) (107) 11 102 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 102)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 102)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_102 = true := by rfl

def hp1Cert_m6_11_116 : List CertTree :=
[(B 0x433e3d3c3b3836342e2d2c 60 (P 0x61595344) D),(B 0x473e3b362d2c28272322 60 (B 0xa18f7469685738 57 D (P 0x896f6e62)) D),(B 0x3e3c3b3631 60 (P 0x5f59575338) D),(P 0x3f3e3c),(B 0xac6d615e55433e3c3b36 35 D (P 0x4f4c37)),(B 0x5b4fb561433e3c3b363431 60 (B 0x6e534b38 65 (P 0x3d) (P 0x3a)) D),(B 0x433e3d3c3b38 60 (P 0x44) D),(B 0x563e3c3b37362d2c2827 60 (P 0x575344433d38) D),(P 0x47453f3e),(B 0x473e3b36312d2c2827252322 60 (B 0xa17f746e69685738 72 (P 0x33) (P 0x3f)) D),(B 0x473e3b3631302c28272322211a16 72 (P 0xb4715d4b444033) (B 0x33 32 (P 0x4b43423f3d38371c) (B 0 65 (P 0x695a524b423f3a34) (B 0x4b 57 (B 0x625c5a4d423f35 86 D (P 0x633d)) (P 0x6e635d54aca7564d42)))))]

theorem checkHp1_m6_11_116 : checkKAll (-6) (121) 11 116 (Nat.land 0x10004010c121821204000900020800 (rangeMask 11 116)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 116)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_11_116 = true := by rfl

def hp0Cert_m6_11 : List (List CertTree) := [hp1Cert_m6_11_60,hp1Cert_m6_11_65,hp1Cert_m6_11_71,hp1Cert_m6_11_72,hp1Cert_m6_11_77,hp1Cert_m6_11_80,hp1Cert_m6_11_86,hp1Cert_m6_11_87,hp1Cert_m6_11_92,hp1Cert_m6_11_102,hp1Cert_m6_11_116]

theorem checkHp0_m6_11 : checkHp0Cert (-6) 0x10004010c121821204000900020800 11 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [17,32,35,50,57,60,65,71,72,77,80,86,87,92,102,116] hp0Cert_m6_11 = true := by
  unfold hp0Cert_m6_11
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_11_116 ?_
  rfl

def hp1Cert_m6_17_60 : List CertTree :=
[(B 0x6c6661605e5a585552 35 D (K 0)),(K 0x6f6b),(B 0x6e605b57 32 (B 0x5a 35 D (K 0)) (B 0x5a 35 (K 0x5d) (K 0x5d))),(P 0x6c63605d5b5a5857)]

theorem checkHp1_m6_17_60 : checkKAll (-6) (71) 17 60 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 60)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_60 = true := by rfl

def hp1Cert_m6_17_65 : List CertTree :=
[(P 0x68615f5d5a58575655524d4b46)]

theorem checkHp1_m6_17_65 : checkKAll (-6) (76) 17 65 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 65)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_65 = true := by rfl

def hp1Cert_m6_17_71 : List CertTree :=
[(P 0x625d59575552504f4b47)]

theorem checkHp1_m6_17_71 : checkKAll (-6) (82) 17 71 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 71)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 71)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_71 = true := by rfl

def hp1Cert_m6_17_72 : List CertTree :=
[(P 0x5e5752514f4643),(B 0xa1716e6b5f5552514f4e4d463d 60 (P 0x3f) D),(P 0x6b65595251504f4e4c4b47403a3736)]

theorem checkHp1_m6_17_72 : checkKAll (-6) (83) 17 72 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 72)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 72)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_72 = true := by rfl

def hp1Cert_m6_17_77 : List CertTree :=
[(B 0x585352514f4a 60 (B 0x694b 35 D (B 0 57 D (B 0 50 (K 0x55) (K 0x55)))) D),(B 0x695a5352514f 57 D (B 0 35 (B 0x4c 50 (K 0x55) (K 0x55)) (B 0x4c 50 (K 0x55) (K 0x55)))),(B 0xa06e65625f5e53524a46413c 60 (P 0x3f) D),(B 0x5f53514a434134 60 (P 0x59573f) D)]

theorem checkHp1_m6_17_77 : checkKAll (-6) (88) 17 77 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 77)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 77)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_77 = true := by rfl

def hp1Cert_m6_17_80 : List CertTree :=
[(B 0x70615c5251504746433e 60 (B 0x74694b 35 D (B 0 57 D (B 0 50 (K 0x55) (K 0x55)))) D),(B 0x6a9a705b5150 60 (B 0x4b 32 D (B 0 57 D (B 0 50 (K 0x55) (K 0x55)))) D),(B 0x9169605d5c5957504b494743 32 (P 0x5a) (B 0 57 D (B 0 50 (K 0x55) (K 0x55)))),(B 0x716e6d6b615251504746433e 60 (P 0x4b) D),(B 0x6b685c525047433e3c 60 (P 0x5d594b42) D),(P 0x62605c5451504e),(P 0x6d625f5e51504f4c47)]

theorem checkHp1_m6_17_80 : checkKAll (-6) (91) 17 80 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 80)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_80 = true := by rfl

def hp1Cert_m6_17_86 : List CertTree :=
[(B 0x615652514e4b4a464341403c38 35 D (P 0x644f3a)),(B 0x56544f4e4b4a43413c38 60 (P 0x57423f) D),(P 0x534f4b4a4643),(B 0xaf9a976758514f4e4b4a4341403c 60 (P 0x3f) D),(B 0x70615e52514f4e4b4a464341403d3c38 35 (P 0x6d54) (P 0x3a)),(B 0x6e5c56514e4b4a4341403d3836 60 (P 0x3f) D),(B 0x5c59564f4a4341403c3833 60 (P 0x5342) D)]

theorem checkHp1_m6_17_86 : checkKAll (-6) (97) 17 86 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 86)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 86)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_86 = true := by rfl

def hp1Cert_m6_17_87 : List CertTree :=
[(B 0x5b54 60 (P 0x625d574e) D),(P 0x544f4340),(B 0x97946e6b5f524d403d3c 60 (P 0x544f3f) D),(B 0x68655e595247403c3a37 57 (P 0x605c4c) (P 0x74724c42)),(B 0x615f53524b4a46433c373430 57 (P 0x56) (P 0x609b6e6242)),(B 0xa3625f5c5045 57 (P 0x6b5a) (P 0x716b)),(B 0x59564a4341403d3c38302827 60 (P 0x655c574945423f) D)]

theorem checkHp1_m6_17_87 : checkKAll (-6) (98) 17 87 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 87)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 87)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 87)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_87 = true := by rfl

def hp1Cert_m6_17_92 : List CertTree :=
[(B 0x585352504b 60 (P 0x5a) D),(B 0x705b5655504f4e 60 (P 0x5d) D),(P 0x5552504f4e),(P 0x56555351504e),(B 0x5853504f4b 60 (P 0x5a) D),(B 0x56504e44 60 (P 0x6857) D),(B 0x5653504442403f3d 57 (P 0x5f5a) (P 0x655f))]

theorem checkHp1_m6_17_92 : checkKAll (-6) (103) 17 92 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 92)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_92 = true := by rfl

def hp1Cert_m6_17_102 : List CertTree :=
[(B 0x514e4b4543423f3d3c 35 (P 0x605d5b544c) (B 0x5d3a 50 (P 0x6c6349) (B 0x49 72 (P 0x60) (B 0x46 77 D (P 0x64))))),(B 0x453f3d 32 (P 0x5d5b54514e4c4b43423c) (B 0x423c 50 (P 0x5c5b54514e4c4b43) (B 0x544e 80 (P 0x70625f5149433e) (B 0x43 57 (P 0x725b5550) (B 0x5b 65 (P 0x706b524d) (B 0 71 (P 0x83706b655947) (P 0x706fa09b9a6b))))))),(P 0x5c5b544b),(B 0x514b 65 (P 0x4d4c) (B 0x5f 50 (P 0x4e) (P 0x6a))),(P 0x5f534c),(B 0xa3625f5c45 57 (P 0x716b55) (B 0x6b 50 (P 0x614e) (P 0x544e))),(B 0xa35c59564a43 57 (P 0xaaa7976b65) (P 0x74655a)),(B 0x514e4b4543423f3d3c 72 (P 0x46) (B 0x8f6c46 35 (P 0x5b3a) (P 0x603a))),(B 0x565350443d3a 57 (B 0x655f5a 32 D (B 0 87 D (P 0x3c))) (P 0x6054aa9d655f5a))]

theorem checkHp1_m6_17_102 : checkKAll (-6) (113) 17 102 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 102)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_102 = true := by rfl

def hp1Cert_m6_17_116 : List CertTree :=
[(B 0x43423e3d3c3b38 60 (P 0x6c6253) D),(B 0x47403e3c3b3a38 60 (P 0x50) D),(P 0x55),(B 0x70 50 (P 0x6746) (P 0x6a46)),(P 0x4745),(B 0x4f4743403e 60 (P 0x50) D),(P 0x5647403e3c3b3a3836)]

theorem checkHp1_m6_17_116 : checkKAll (-6) (127) 17 116 (Nat.land 0x10004010c121821204000900020800 (rangeMask 17 116)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 116)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 116)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_17_116 = true := by rfl

def hp0Cert_m6_17 : List (List CertTree) := [hp1Cert_m6_17_60,hp1Cert_m6_17_65,hp1Cert_m6_17_71,hp1Cert_m6_17_72,hp1Cert_m6_17_77,hp1Cert_m6_17_80,hp1Cert_m6_17_86,hp1Cert_m6_17_87,hp1Cert_m6_17_92,hp1Cert_m6_17_102,hp1Cert_m6_17_116]

theorem checkHp0_m6_17 : checkHp0Cert (-6) 0x10004010c121821204000900020800 17 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [32,35,50,57,60,65,71,72,77,80,86,87,92,102,116] hp0Cert_m6_17 = true := by
  unfold hp0Cert_m6_17
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_17_116 ?_
  rfl

def hp1Cert_m6_32_60 : List CertTree :=
[(P 0x82756f6c6b6961605b5a5251),(B 0x6e6a68605c5a5852 35 D (K 0)),(P 0x6d6c6b696761605b5a5251)]

theorem checkHp1_m6_32_60 : checkKAll (-6) (86) 32 60 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 60)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 60)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_60 = true := by rfl

def hp1Cert_m6_32_65 : List CertTree :=
[(B 0xa36361605a56544f4d4c 60 (P 0x67624b48) D),(P 0x8a8775716d6b696861605a594d4b49484643)]

theorem checkHp1_m6_32_65 : checkKAll (-6) (91) 32 65 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 65)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 65)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_65 = true := by rfl

def hp1Cert_m6_32_71 : List CertTree :=
[(B 0x757068605a4743403d3c3a 60 (P 0x64494846423f) D),(P 0x53514f4e4b48474643)]

theorem checkHp1_m6_32_71 : checkKAll (-6) (97) 32 71 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 71)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 71)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 71)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_71 = true := by rfl

def hp1Cert_m6_32_72 : List CertTree :=
[(B 0x75615a403c37 60 (P 0x727068605d524f4e4b48) D),(P 0x62615e5a524f4b484643),(B 0x716b614f4d4c4946 60 (P 0x554e48) D),(B 0x756d6b6847433d3c 60 (P 0x655a59534f4e4b48) D)]

theorem checkHp1_m6_32_72 : checkKAll (-6) (98) 32 72 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 72)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 72)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 72)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_72 = true := by rfl

def hp1Cert_m6_32_77 : List CertTree :=
[(B 0x6362615e5b5a514c4a4241403d 50 D (P 0x6a)),(B 0x695f5e 57 D (B 0 50 (K 0x5b) (K 0x5b))),(P 0x9d94747271706b615e4a),(B 0x6d614a42413d 60 (P 0x59534e48) D)]

theorem checkHp1_m6_32_77 : checkKAll (-6) (103) 32 77 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 77)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 77)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_77 = true := by rfl

def hp1Cert_m6_32_80 : List CertTree :=
[(B 0x5a544c47453e3a 60 (P 0x745c53524b48) D),(B 0x6a5e5c52514c47 60 (B 0x5a48 35 D (B 0 57 D (K 0))) D),(B 0x6c61605c5a585552514c 35 (B 0x53 57 (K 0) (P 0x4e)) (B 0x53 57 D (K 0))),(B 0x716d615c514c47 60 (P 0x625f5a4b) D),(B 0x6b68615c5b55514c4742403e 60 (P 0x48) D),(B 0x5c544c47423e 60 (P 0x48) D),(B 0x62614c473e3d3a 60 (P 0x5953524b48) D)]

theorem checkHp1_m6_32_80 : checkKAll (-6) (106) 32 80 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 80)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 80)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_80 = true := by rfl

def hp1Cert_m6_32_86 : List CertTree :=
[(B 0x59a29675382b2a 60 (P 0x6c5a5853524f4c4b4541) D),(B 0x70968e75645a5954524c4b4a403c38 60 (P 0x3f) D),(P 0x45),(P 0x44),(P 0x615b5a595655524f4c4b4a),(P 0xa07f75706967615a59565552514f4b4a43403c38),(B 0x96755d5c59524a403c3836 57 (P 0x3e) (P 0x5a4d42)),(B 0x709675615a594a40383431 60 (P 0x4844) D)]

theorem checkHp1_m6_32_86 : checkKAll (-6) (112) 32 86 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 86)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 86)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 86)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_86 = true := by rfl

def hp1Cert_m6_32_87 : List CertTree :=
[(B 0x5d5a554f4e 60 (P 0x6c) D),(P 0x945e5d5c5a4b46),(P 0x65646258545250),(P 0x534f),(P 0x615f5a5855544d4b),(P 0x5b5a59544b494746),(B 0x63605d5a54514e4c 50 (P 0x5c5b) (P 0x6e6c49)),(B 0x70615a5553524b4341403f 57 (P 0x4c) (P 0x8c856e6251)),(P 0x5d5a),(B 0x5956524b4a403f38 60 (P 0x655a589c68534e) D)]

theorem checkHp1_m6_32_87 : checkKAll (-6) (113) 32 87 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 87)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 87)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 87)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_87 = true := by rfl

def hp1Cert_m6_32_92 : List CertTree :=
[(B 0x75322a2825 60 (P 0x69685f5652504f48443b) D),(B 0x5e5b565352514c4642403b 60 (P 0x4844) D),(P 0x48463f3c),(B 0x856d6a56555351504f4c4b464342403c 60 (P 0x4844) D),(P 0x6a605653514f4c4b49464443403d3c3a),(B 0xa66e6056545352504c473c 60 (P 0x4844) D),(P 0x3d3c373432),(B 0x967532 60 (P 0x484442403b) D),(P 0x5f5d565352)]

theorem checkHp1_m6_32_92 : checkKAll (-6) (118) 32 92 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 92)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_92 = true := by rfl

private abbrev v_m6_32_102_0 := verifyTree (-6) (128) 32 102 3 false (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_32_102_0l : CertTree := (P 0x585552514f4e4b2d)
theorem ct_m6_32_102_0l : v_m6_32_102_0 25 0x40008000000000000900000000 0x4010c121821204000900000000 0x20080090c325860a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0l = true :=
  verifyTree_P (Pr1 := 0x40008000000000000900000000) (Pc1 := 0x4010c121821204000900000000) (rem1 := 0x200800904125860a4c108000204800) (m1 := 0x200000000000000000000000004800) (c1 := [(0x200000000000000000000000004800,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m6_32_102_0rl : CertTree := (P 0x5a58524f4e4b30)
theorem ct_m6_32_102_0rl : v_m6_32_102_0 24 0x40000000000004000900000000 0x40104121821204000900000000 0x20080090c325820a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rl = true :=
  verifyTree_P (Pr1 := 0x40000000000004000900000000) (Pc1 := 0x40104121821204000900000000) (rem1 := 0x20080090c325820a48808000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m6_32_102_0rrl : CertTree := (P 0x595654524f4e4b462e2b28)
theorem ct_m6_32_102_0rrl : v_m6_32_102_0 23 0x40004000000000000900000000 0x40104121821200000900000000 0x20080090c325820a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrl = true :=
  verifyTree_P (Pr1 := 0x40004000000000000900000000) (Pc1 := 0x40004021821200000900000000) (rem1 := 0x200800908225820a4c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m6_32_102_0rrrl : CertTree := (P 0x6c685d5a4e4b4948)
theorem ct_m6_32_102_0rrrl : v_m6_32_102_0 22 0x40000000001000000900000000 0x40100121821200000900000000 0x20080090c325800a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrrl = true :=
  verifyTree_P (Pr1 := 0x40000000001000000900000000) (Pc1 := 0x40100121821200000900000000) (rem1 := 0x20080090c325800a0c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m6_32_102_0rrrrl : CertTree := (P 0x726f696361605e453d)
theorem ct_m6_32_102_0rrrrl : v_m6_32_102_0 21 0x40000020000000000900000000 0x40100121820200000900000000 0x20080090c325800a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrrrl = true :=
  verifyTree_P (Pr1 := 0x40000020000000000900000000) (Pc1 := 0x40100121020200000900000000) (rem1 := 0x20080090c305000a4c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m6_32_102_0rrrrrll : CertTree := (P 0x56554d4b41)
theorem ct_m6_32_102_0rrrrrll : v_m6_32_102_0 19 0x40000000800200000900000000 0x40100101800200000900000000 0x20080080c20100080c800000004800 0x200000004200000000800000004800 [(0x200000004200000000800000004800,0)] t_m6_32_102_0rrrrrll = true := by rfl
def t_m6_32_102_0rrrrrlr : CertTree := (B 0x4b 92 D (B 0x28 72 (B 0x463c 80 (X 0x4e34 (LeafCert.inLossNotExtra [11] [(50,[(-52,1)])] [50] [[(11,1),(14,1),(47,1),(50,2),(51,1),(59,1),(81,1),(86,1),(87,1),(95,1),(117,1)]])) (X 0x4e34 (LeafCert.inLossNotExtra [11] [(50,[(-52,1)])] [50] [[(11,1),(14,1),(47,1),(50,2),(51,1),(81,1),(86,1),(87,1),(117,1)]]))) (B 0x463c 80 (X 0x4e34 (LeafCert.inLossNotExtra [11] [(50,[(-52,1)])] [50] [[(11,1),(14,1),(47,1),(50,2),(59,1),(81,1),(86,1),(95,1),(117,1)]])) (X 0x4e34 (LeafCert.inLossNotExtra [11] [(50,[(-52,1)])] [50] [[(11,1),(14,1),(47,1),(50,2),(81,1),(86,1),(117,1)]])))))
theorem ct_m6_32_102_0rrrrrlr : v_m6_32_102_0 19 0x40000000800000000900000000 0x40100101800000000900000000 0x20080080c20100080c800000004800 0x200000004200000000800000004800 [(0x200000004200000000800000004800,0)] t_m6_32_102_0rrrrrlr = true := by rfl
def t_m6_32_102_0rrrrrl : CertTree := (B 0xa38f6b69685e5947433d 57 t_m6_32_102_0rrrrrll t_m6_32_102_0rrrrrlr)
theorem ct_m6_32_102_0rrrrrl : v_m6_32_102_0 20 0x40000000800000000900000000 0x40100101820200000900000000 0x20080090c325800a4c908000204800 0x200000100200000000808000004800 [(0x100000000000008000000000,0),(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrrrrl = true :=
  verifyTree_B (Pr1 := 0x40000000800000000900000000) (Pc1 := 0x40100101800200000900000000) (rem1 := 0x20080090c325000a4c908000204800) (m1 := 0x200000100200000000808000004800) (c1 := [(0x100000000000008000000000,0),(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (r2 := 0x20080080c20100080c800000004800) (m2 := 0x200000004200000000800000004800) (c2 := [(0x200000004200000000800000004800,0)]) rfl rfl rfl ct_m6_32_102_0rrrrrll ct_m6_32_102_0rrrrrlr
def t_m6_32_102_0rrrrrrl : CertTree := (P 0x6f624b41)
theorem ct_m6_32_102_0rrrrrrl : v_m6_32_102_0 19 0x40000000000200000900000000 0x40100101020200000900000000 0x200800908325800a4c908000204800 0x200000100200000004808000004800 [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)] t_m6_32_102_0rrrrrrl = true := by rfl
def t_m6_32_102_0rrrrrrrll : CertTree := (B 0x60503c 65 (B 0x433f 80 D (K 0x34)) (B 0x433f 80 (K 0x4e34) (K 0x4e34)))
theorem ct_m6_32_102_0rrrrrrrll : v_m6_32_102_0 17 0x40100001000000000900000000 0x40100101020000000900000000 0x20080080832080080c900000004800 0x200800000200800004800000004800 [(0x200800000200800004800000004800,0)] t_m6_32_102_0rrrrrrrll = true := by rfl
def t_m6_32_102_0rrrrrrrlr : CertTree := (B 0x60503c 65 (B 0x433f 80 D (K 0x34)) (B 0x433f 80 (K 0x4e34) (K 0x4e34)))
theorem ct_m6_32_102_0rrrrrrrlr : v_m6_32_102_0 17 0x40100000000000000900000000 0x40100100020000000900000000 0x20080080832080080c900000004800 0x200800000200800004800000004800 [(0x200800000200800004800000004800,0)] t_m6_32_102_0rrrrrrrlr = true := by rfl
def t_m6_32_102_0rrrrrrrl : CertTree := (B 0xa056534f322b 72 t_m6_32_102_0rrrrrrrll t_m6_32_102_0rrrrrrrlr)
theorem ct_m6_32_102_0rrrrrrrl : v_m6_32_102_0 18 0x40100000000000000900000000 0x40100101020000000900000000 0x200800908324800a4c908000204800 0x200000100200000004808000004800 [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)] t_m6_32_102_0rrrrrrrl = true :=
  verifyTree_B (Pr1 := 0x40100000000000000900000000) (Pc1 := 0x40100101020000000900000000) (rem1 := 0x200800808324800a4c900000204800) (m1 := 0x200000000200000004800000004800) (c1 := [(0x200000000200000004800000004800,0)]) (r2 := 0x20080080832080080c900000004800) (m2 := 0x200800000200800004800000004800) (c2 := [(0x200800000200800004800000004800,0)]) rfl rfl rfl ct_m6_32_102_0rrrrrrrll ct_m6_32_102_0rrrrrrrlr
def t_m6_32_102_0rrrrrrrrl : CertTree := (B 0x5f4e3734 65 D (B 0x55 72 (K 0x463c) (K 0x463c)))
theorem ct_m6_32_102_0rrrrrrrrl : v_m6_32_102_0 17 0x40000100000000000900000000 0x40000101020000000900000000 0x20000090832000084c908000004800 0x200000100220000044808000004800 [(0x20000040000000000000,0),(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)] t_m6_32_102_0rrrrrrrrl = true := by rfl
def t_m6_32_102_0rrrrrrrrr : CertTree := (B 0x4e3734 72 (B 0x603c 65 (K 0x46433f) (K 0x46433f)) (B 0x605d3c 65 (K 0x433f) (K 0x433f)))
theorem ct_m6_32_102_0rrrrrrrrr : v_m6_32_102_0 17 0x40000000000000000900000000 0x40000001020000000900000000 0x20000090832000084c908000004800 0x200000100220000044808000004800 [(0x20000040000000000000,0),(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)] t_m6_32_102_0rrrrrrrrr = true := by rfl
def t_m6_32_102_0rrrrrrrr : CertTree := (B 0xa3a05a4f2b28 80 t_m6_32_102_0rrrrrrrrl t_m6_32_102_0rrrrrrrrr)
theorem ct_m6_32_102_0rrrrrrrr : v_m6_32_102_0 18 0x40000000000000000900000000 0x40000101020000000900000000 0x200800908324800a4c908000204800 0x200000100200000004808000004800 [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)] t_m6_32_102_0rrrrrrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40000101020000000900000000) (rem1 := 0x200800908324800a4c908000204800) (m1 := 0x200000100200000004808000004800) (c1 := [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)]) (r2 := 0x20000090832000084c908000004800) (m2 := 0x200000100220000044808000004800) (c2 := [(0x20000040000000000000,0),(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)]) rfl rfl rfl ct_m6_32_102_0rrrrrrrrl ct_m6_32_102_0rrrrrrrrr
def t_m6_32_102_0rrrrrrr : CertTree := (B 0x4b 92 t_m6_32_102_0rrrrrrrl t_m6_32_102_0rrrrrrrr)
theorem ct_m6_32_102_0rrrrrrr : v_m6_32_102_0 19 0x40000000000000000900000000 0x40100101020000000900000000 0x200800908325800a4c908000204800 0x200000100200000004808000004800 [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)] t_m6_32_102_0rrrrrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40100101020000000900000000) (rem1 := 0x200800908325800a4c908000204800) (m1 := 0x200000100200000004808000004800) (c1 := [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)]) (r2 := 0x200800908324800a4c908000204800) (m2 := 0x200000100200000004808000004800) (c2 := [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)]) rfl rfl rfl ct_m6_32_102_0rrrrrrrl ct_m6_32_102_0rrrrrrrr
def t_m6_32_102_0rrrrrr : CertTree := (B 0x61453d 57 t_m6_32_102_0rrrrrrl t_m6_32_102_0rrrrrrr)
theorem ct_m6_32_102_0rrrrrr : v_m6_32_102_0 20 0x40000000000000000900000000 0x40100101020200000900000000 0x20080090c325800a4c908000204800 0x200000100200000000808000004800 [(0x100000000000008000000000,0),(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrrrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40100101020200000900000000) (rem1 := 0x20080090c325800a4c908000204800) (m1 := 0x200000100200000000808000004800) (c1 := [(0x100000000000008000000000,0),(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (r2 := 0x200800908325800a4c908000204800) (m2 := 0x200000100200000004808000004800) (c2 := [(0x200000000200000004800000004800,0),(0x100000000000008000000000,0)]) rfl rfl rfl ct_m6_32_102_0rrrrrrl ct_m6_32_102_0rrrrrrr
def t_m6_32_102_0rrrrr : CertTree := (B 0x3a 71 t_m6_32_102_0rrrrrl t_m6_32_102_0rrrrrr)
theorem ct_m6_32_102_0rrrrr : v_m6_32_102_0 21 0x40000000000000000900000000 0x40100101820200000900000000 0x20080090c325800a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40100101820200000900000000) (rem1 := 0x20080090c325800a4c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (r2 := 0x20080090c325800a4c908000204800) (m2 := 0x200000100200000000808000004800) (c2 := [(0x100000000000008000000000,0),(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) rfl rfl rfl ct_m6_32_102_0rrrrrl ct_m6_32_102_0rrrrrr
def t_m6_32_102_0rrrr : CertTree := (B 0 77 t_m6_32_102_0rrrrl t_m6_32_102_0rrrrr)
theorem ct_m6_32_102_0rrrr : v_m6_32_102_0 22 0x40000000000000000900000000 0x40100121820200000900000000 0x20080090c325800a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40100121820200000900000000) (rem1 := 0x20080090c325800a4c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (r2 := 0x20080090c325800a4c908000204800) (m2 := 0x200000000200000000800000004800) (c2 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) rfl rfl rfl ct_m6_32_102_0rrrrl ct_m6_32_102_0rrrrr
def t_m6_32_102_0rrr : CertTree := (B 0x54 60 t_m6_32_102_0rrrl t_m6_32_102_0rrrr)
theorem ct_m6_32_102_0rrr : v_m6_32_102_0 23 0x40000000000000000900000000 0x40100121821200000900000000 0x20080090c325820a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rrr = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40100121821200000900000000) (rem1 := 0x20080090c325820a4c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (r2 := 0x20080090c325800a4c908000204800) (m2 := 0x200000000200000000800000004800) (c2 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) rfl rfl rfl ct_m6_32_102_0rrrl ct_m6_32_102_0rrrr
def t_m6_32_102_0rr : CertTree := (B 0 86 t_m6_32_102_0rrl t_m6_32_102_0rrr)
theorem ct_m6_32_102_0rr : v_m6_32_102_0 24 0x40000000000000000900000000 0x40104121821200000900000000 0x20080090c325820a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0rr = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40104121821200000900000000) (rem1 := 0x20080090c325820a4c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (r2 := 0x20080090c325820a4c908000204800) (m2 := 0x200000000200000000800000004800) (c2 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) rfl rfl rfl ct_m6_32_102_0rrl ct_m6_32_102_0rrr
def t_m6_32_102_0r : CertTree := (B 0x51 50 t_m6_32_102_0rl t_m6_32_102_0rr)
theorem ct_m6_32_102_0r : v_m6_32_102_0 25 0x40000000000000000900000000 0x40104121821204000900000000 0x20080090c325860a4c908000204800 0x200000000200000000800000004800 [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)] t_m6_32_102_0r = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x40104121821204000900000000) (rem1 := 0x20080090c325860a4c908000204800) (m1 := 0x200000000200000000800000004800) (c1 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) (r2 := 0x20080090c325820a4c908000204800) (m2 := 0x200000000200000000800000004800) (c2 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) rfl rfl rfl ct_m6_32_102_0rl ct_m6_32_102_0rr
def t_m6_32_102_0 : CertTree := (B 0x75422a2524 87 t_m6_32_102_0l t_m6_32_102_0r)
theorem ct_m6_32_102_0 : v_m6_32_102_0 26 0x40000000000000000900000000 0x4010c121821204000900000000 0x204a0090c325860a4c908040224800 0x200000000000000000000000004800 [(0x200000000000000000000000004800,0)] t_m6_32_102_0 = true :=
  verifyTree_B (Pr1 := 0x40000000000000000900000000) (Pc1 := 0x4010c121821204000900000000) (rem1 := 0x204a0090c325860a4c908040224800) (m1 := 0x200000000000000000000000004800) (c1 := [(0x200000000000000000000000004800,0)]) (r2 := 0x20080090c325860a4c908000204800) (m2 := 0x200000000200000000800000004800) (c2 := [(0x200000000800000000000,0),(0x200000000000000000000000004800,0)]) rfl rfl rfl ct_m6_32_102_0l ct_m6_32_102_0r
theorem ct_m6_32_102_0_k : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 35 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_32_102_0 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000000000900000000) (Pc2 := 0x4010c121821204000900000000) (r2 := 0x304a0090c325860a4c908040224800) (m2 := 0) (c2 := []) (r3 := 0x204a0090c325860a4c908040224800) (m3 := 0x200000000000000000000000004800) (c3 := [(0x200000000000000000000000004800,0)]) rfl rfl rfl ct_m6_32_102_0
private abbrev v_m6_32_102_1 := verifyTree (-6) (128) 32 102 18 false (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_32_102_1l : CertTree := (P 0x4844)
theorem ct_m6_32_102_1l : v_m6_32_102_1 25 0x40000000001004000100000000 0x40000121821204000100000000 0x20080090c325820a48808020200800 0x200800000200820200800020200800 [(0x200020000800000000000,0),(0x800200000000000000,0),(0x200000000000000000000020000800,0),(0x800000000000000000000200000,0)] t_m6_32_102_1l = true := by rfl
def t_m6_32_102_1rl : CertTree := (P 0x47433d3c)
theorem ct_m6_32_102_1rl : v_m6_32_102_1 24 0x40000000800004000100000000 0x40000121820204000100000000 0x20080090c325820a48808020200800 0x200800000200820200808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0),(0x800200000000000000,0)] t_m6_32_102_1rl = true := by rfl
def t_m6_32_102_1rrl : CertTree := (P 0x4d4b433c)
theorem ct_m6_32_102_1rrl : v_m6_32_102_1 23 0x40000000020004000100000000 0x40000121020204000100000000 0x200800908325020848808020200800 0x200800000200020000808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)] t_m6_32_102_1rrl = true := by rfl
def t_m6_32_102_1rrrl : CertTree := (P 0x6b5c4d)
theorem ct_m6_32_102_1rrrl : v_m6_32_102_1 22 0x40000000000204000100000000 0x40000121000204000100000000 0x200800908225020848808020200800 0x200800000200020000808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)] t_m6_32_102_1rrrl = true := by rfl
def t_m6_32_102_1rrrrl : CertTree := (P 0x5d5b4b494137)
theorem ct_m6_32_102_1rrrrl : v_m6_32_102_1 21 0x40000020000004000100000000 0x40000121000004000100000000 0x200800908225020848808020200800 0x200800000200020000808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)] t_m6_32_102_1rrrrl = true :=
  verifyTree_P (Pr1 := 0x40000020000004000100000000) (Pc1 := 0x40000121000004000100000000) (rem1 := 0x200800908205020848808020200800) (m1 := 0x200800000200020000808020200800) (c1 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m6_32_102_1rrrrr : CertTree := (B 0x5b4b4937 80 (B 0x3e34 72 (K 0x5c584e3c) (K 0x584e463c)) (B 0x945c34 72 (K 0x604e3c) (K 0x4e463c)))
theorem ct_m6_32_102_1rrrrr : v_m6_32_102_1 21 0x40000000000004000100000000 0x40000101000004000100000000 0x200800908225020848808020200800 0x200800000200020000808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)] t_m6_32_102_1rrrrr = true := by rfl
def t_m6_32_102_1rrrr : CertTree := (B 0 77 t_m6_32_102_1rrrrl t_m6_32_102_1rrrrr)
theorem ct_m6_32_102_1rrrr : v_m6_32_102_1 22 0x40000000000004000100000000 0x40000121000004000100000000 0x200800908225020848808020200800 0x200800000200020000808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)] t_m6_32_102_1rrrr = true :=
  verifyTree_B (Pr1 := 0x40000000000004000100000000) (Pc1 := 0x40000121000004000100000000) (rem1 := 0x200800908225020848808020200800) (m1 := 0x200800000200020000808020200800) (c1 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)]) (r2 := 0x200800908225020848808020200800) (m2 := 0x200800000200020000808020200800) (c2 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)]) rfl rfl rfl ct_m6_32_102_1rrrrl ct_m6_32_102_1rrrrr
def t_m6_32_102_1rrr : CertTree := (B 0x43 57 t_m6_32_102_1rrrl t_m6_32_102_1rrrr)
theorem ct_m6_32_102_1rrr : v_m6_32_102_1 23 0x40000000000004000100000000 0x40000121000204000100000000 0x200800908325020848808020200800 0x200800000200020000808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)] t_m6_32_102_1rrr = true :=
  verifyTree_B (Pr1 := 0x40000000000004000100000000) (Pc1 := 0x40000121000204000100000000) (rem1 := 0x200800908325020848808020200800) (m1 := 0x200800000200020000808020200800) (c1 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)]) (r2 := 0x200800908225020848808020200800) (m2 := 0x200800000200020000808020200800) (c2 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)]) rfl rfl rfl ct_m6_32_102_1rrrl ct_m6_32_102_1rrrr
def t_m6_32_102_1rr : CertTree := (B 0x5e3d 65 t_m6_32_102_1rrl t_m6_32_102_1rrr)
theorem ct_m6_32_102_1rr : v_m6_32_102_1 24 0x40000000000004000100000000 0x40000121020204000100000000 0x20080090c325820a48808020200800 0x200800000200820200808020200800 [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0),(0x800200000000000000,0)] t_m6_32_102_1rr = true :=
  verifyTree_B (Pr1 := 0x40000000000004000100000000) (Pc1 := 0x40000121020204000100000000) (rem1 := 0x20080090c325820a48808020200800) (m1 := 0x200800000200820200808020200800) (c1 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0),(0x800200000000000000,0)]) (r2 := 0x200800908325020848808020200800) (m2 := 0x200800000200020000808020200800) (c2 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0)]) rfl rfl rfl ct_m6_32_102_1rrl ct_m6_32_102_1rrr
def t_m6_32_102_1r : CertTree := (B 0x523a 71 t_m6_32_102_1rl t_m6_32_102_1rr)
theorem ct_m6_32_102_1r : v_m6_32_102_1 25 0x40000000000004000100000000 0x40000121820204000100000000 0x20080090c325820a48808020200800 0x200800000200820200800020200800 [(0x200020000800000000000,0),(0x800200000000000000,0),(0x200000000000000000000020000800,0),(0x800000000000000000000200000,0)] t_m6_32_102_1r = true :=
  verifyTree_B (Pr1 := 0x40000000000004000100000000) (Pc1 := 0x40000121820204000100000000) (rem1 := 0x20080090c325820a48808020200800) (m1 := 0x200800000200820200800020200800) (c1 := [(0x200020000800000000000,0),(0x800200000000000000,0),(0x200000000000000000000020000800,0),(0x800000000000000000000200000,0)]) (r2 := 0x20080090c325820a48808020200800) (m2 := 0x200800000200820200808020200800) (c2 := [(0x200000000200020000800020000800,0),(0x800000000000000008000200000,0),(0x800200000000000000,0)]) rfl rfl rfl ct_m6_32_102_1rl ct_m6_32_102_1rr
def t_m6_32_102_1 : CertTree := (B 0x54514c423631 60 t_m6_32_102_1l t_m6_32_102_1r)
theorem ct_m6_32_102_1 : v_m6_32_102_1 26 0x40000000000004000100000000 0x40000121821204000100000000 0x20080090c325860a48808860200800 0x200800000000000000000020200800 [(0x200000000000000000000020000800,0),(0x800000000000000000000200000,0)] t_m6_32_102_1 = true :=
  verifyTree_B (Pr1 := 0x40000000000004000100000000) (Pc1 := 0x40000121821204000100000000) (rem1 := 0x20080090c325860a48808860200800) (m1 := 0x200800000000000000000020200800) (c1 := [(0x200000000000000000000020000800,0),(0x800000000000000000000200000,0)]) (r2 := 0x20080090c325820a48808020200800) (m2 := 0x200800000200820200800020200800) (c2 := [(0x200020000800000000000,0),(0x800200000000000000,0),(0x200000000000000000000020000800,0),(0x800000000000000000000200000,0)]) rfl rfl rfl ct_m6_32_102_1l ct_m6_32_102_1r
theorem ct_m6_32_102_1_k : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 50 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_32_102_1 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000000004000100000000) (Pc2 := 0x40000121821204000100000000) (r2 := 0x304a0090c325860a48808860224800) (m2 := 0) (c2 := []) (r3 := 0x20080090c325860a48808860200800) (m3 := 0x200800000000000000000020200800) (c3 := [(0x200000000000000000000020000800,0),(0x800000000000000000000200000,0)]) rfl rfl rfl ct_m6_32_102_1
def t_m6_32_102_2 : CertTree := (P 0x504e4c4b494241)
theorem ct_m6_32_102_2 : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 57 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_32_102_2 = true := by rfl
def t_m6_32_102_3 : CertTree := (P 0x484442)
theorem ct_m6_32_102_3 : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 60 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_32_102_3 = true := by rfl
private abbrev v_m6_32_102_4 := verifyTree (-6) (128) 32 102 33 false (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_32_102_4l : CertTree := (P 0x584b)
theorem ct_m6_32_102_4l : v_m6_32_102_4 25 0x40000000020200000100000000 0x40000020020200000100000000 0x200000000301000000900000000800 0x200000000300000000900000000800 [(0x200000000300000000900000000800,0)] t_m6_32_102_4l = true := by rfl
def t_m6_32_102_4r : CertTree := (K 0x4b)
theorem ct_m6_32_102_4r : v_m6_32_102_4 25 0x40000000020000000100000000 0x40000020020000000100000000 0x200000000301000000900000000800 0x200000000300000000900000000800 [(0x200000000300000000900000000800,0)] t_m6_32_102_4r = true := by rfl
def t_m6_32_102_4 : CertTree := (B 0x6d6a67635d514d4c46454342 57 t_m6_32_102_4l t_m6_32_102_4r)
theorem ct_m6_32_102_4 : v_m6_32_102_4 26 0x40000000020000000100000000 0x40000020020200000100000000 0x20080000032584024c900000200800 0x200800000000000000100000200800 [(0x200000000000000000100000000800,0),(0x800000000000000000000200000,0)] t_m6_32_102_4 = true :=
  verifyTree_B (Pr1 := 0x40000000020000000100000000) (Pc1 := 0x40000020020200000100000000) (rem1 := 0x20080000032584024c900000200800) (m1 := 0x200800000000000000100000200800) (c1 := [(0x200000000000000000100000000800,0),(0x800000000000000000000200000,0)]) (r2 := 0x200000000301000000900000000800) (m2 := 0x200000000300000000900000000800) (c2 := [(0x200000000300000000900000000800,0)]) rfl rfl rfl ct_m6_32_102_4l ct_m6_32_102_4r
theorem ct_m6_32_102_4_k : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 65 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_32_102_4 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000020000000100000000) (Pc2 := 0x40000020020200000100000000) (r2 := 0x304a0090c32584024c908860224800) (m2 := 0) (c2 := []) (r3 := 0x20080000032584024c900000200800) (m3 := 0x200800000000000000100000200800) (c3 := [(0x200000000000000000100000000800,0),(0x800000000000000000000200000,0)]) rfl rfl rfl ct_m6_32_102_4
private abbrev v_m6_32_102_5 := verifyTree (-6) (128) 32 102 31 true (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_32_102_5 : CertTree := (K 0x686561514e4c4b4947464543423f)
theorem ct_m6_32_102_5 : v_m6_32_102_5 26 0x40000000800000000100000000 0x40000000800000000100000000 0x200800004325040a4c900000200800 0x200800004000000000000000200800 [(0x200000004000000000000000000800,0),(0x800000000000000000000200000,0)] t_m6_32_102_5 = true :=
  verifyTree_K (Pr1 := 0x40000000800000000100000000) (Pc1 := 0x40000000800000000100000000) (rem1 := 0x200800004325040a4c900000200800) (m1 := 0x200800004000000000000000200800) (c1 := [(0x200000004000000000000000000800,0),(0x800000000000000000000200000,0)]) (r2 := 0x200000004200000004800000000800) (m2 := 0x200000004200000004800000000800) (c2 := [(0x200000004200000004800000000800,0)]) rfl rfl rfl
theorem ct_m6_32_102_5_k : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 71 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_32_102_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000800000000100000000) (Pc2 := 0x40000000800000000100000000) (r2 := 0x304a0090c325040a4c908860224800) (m2 := 0) (c2 := []) (r3 := 0x200800004325040a4c900000200800) (m3 := 0x200800004000000000000000200800) (c3 := [(0x200000004000000000000000000800,0),(0x800000000000000000000200000,0)]) rfl rfl rfl ct_m6_32_102_5
private abbrev v_m6_32_102_6 := verifyTree (-6) (128) 32 102 30 true (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_32_102_6l : CertTree := (K 0x45433f3d)
theorem ct_m6_32_102_6l : v_m6_32_102_6 25 0x40000001800000000100000000 0x40000021820200000100000000 0x20000000c30000000c900000000800 0x200000008200000008800000000800 [(0x200000008200000008800000000800,0)] t_m6_32_102_6l = true := by rfl
def t_m6_32_102_6r : CertTree := (B 0x453d 57 D (B 0 65 (K 0x433f) (K 0x433f)))
theorem ct_m6_32_102_6r : v_m6_32_102_6 25 0x40000001000000000100000000 0x40000021020200000100000000 0x20000000c30000000c900000000800 0x200000008200000008800000000800 [(0x200000008200000008800000000800,0)] t_m6_32_102_6r = true := by rfl
def t_m6_32_102_6 : CertTree := (B 0xa68c6ea37b7452504e4c42 71 t_m6_32_102_6l t_m6_32_102_6r)
theorem ct_m6_32_102_6 : v_m6_32_102_6 26 0x40000001000000000100000000 0x40000021820200000100000000 0x20080000c324820a4c900000200800 0x200800008000000000000000200800 [(0x200000008000000000000000000800,0),(0x800000000000000000000200000,0)] t_m6_32_102_6 = true :=
  verifyTree_B (Pr1 := 0x40000001000000000100000000) (Pc1 := 0x40000021820200000100000000) (rem1 := 0x20080000c324820a4c900000200800) (m1 := 0x200800008000000000000000200800) (c1 := [(0x200000008000000000000000000800,0),(0x800000000000000000000200000,0)]) (r2 := 0x20000000c30000000c900000000800) (m2 := 0x200000008200000008800000000800) (c2 := [(0x200000008200000008800000000800,0)]) rfl rfl rfl ct_m6_32_102_6l ct_m6_32_102_6r
theorem ct_m6_32_102_6_k : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 72 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_32_102_6 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000001000000000100000000) (Pc2 := 0x40000021820200000100000000) (r2 := 0x304a0090c324820a4c908860224800) (m2 := 0) (c2 := []) (r3 := 0x20080000c324820a4c900000200800) (m3 := 0x200800008000000000000000200800) (c3 := [(0x200000008000000000000000000800,0),(0x800000000000000000000200000,0)]) rfl rfl rfl ct_m6_32_102_6
def t_m6_32_102_7 : CertTree := (P 0x74625b52514e4c4b494542413d)
theorem ct_m6_32_102_7 : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 77 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_32_102_7 = true := by rfl
private abbrev v_m6_32_102_8 := verifyTree (-6) (128) 32 102 22 true (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_32_102_8l : CertTree := (P 0x483a)
theorem ct_m6_32_102_8l : v_m6_32_102_8 25 0x40000100001000000100000000 0x40000121821200000100000000 0x20000090c221800a0c908000000800 0x200000800200800a00800000000800 [(0x200000800000000800000000000800,0),(0x800200000000000000,0),(0x200000000800000000000,0)] t_m6_32_102_8l = true := by rfl
def t_m6_32_102_8rl : CertTree := (P 0x4d)
theorem ct_m6_32_102_8rl : v_m6_32_102_8 24 0x40000100000200000100000000 0x40000121820200000100000000 0x20000090c22100080c900000000800 0x200000800200000800800000000800 [(0x200000800000000800000000000800,0),(0x200000000800000000000,0)] t_m6_32_102_8rl = true := by rfl
def t_m6_32_102_8rr : CertTree := (B 0x7271 65 D (B 0x3f 77 (P 0x4b453d37) (B 0x37 72 (B 0x605c3c 71 (K 0x453d) (K 0x453d)) (B 0x5c463c 71 (K 0x453d) (K 0x453d)))))
theorem ct_m6_32_102_8rr : v_m6_32_102_8 24 0x40000100000000000100000000 0x40000121820000000100000000 0x20000090c22100080c900000000800 0x200000800200000800800000000800 [(0x200000800000000800000000000800,0),(0x200000000800000000000,0)] t_m6_32_102_8rr = true := by rfl
def t_m6_32_102_8r : CertTree := (B 0x623a 57 t_m6_32_102_8rl t_m6_32_102_8rr)
theorem ct_m6_32_102_8r : v_m6_32_102_8 25 0x40000100000000000100000000 0x40000121820200000100000000 0x20000090c221800a0c908000000800 0x200000800200800a00800000000800 [(0x200000800000000800000000000800,0),(0x800200000000000000,0),(0x200000000800000000000,0)] t_m6_32_102_8r = true :=
  verifyTree_B (Pr1 := 0x40000100000000000100000000) (Pc1 := 0x40000121820200000100000000) (rem1 := 0x20000090c221800a0c908000000800) (m1 := 0x200000800200800a00800000000800) (c1 := [(0x200000800000000800000000000800,0),(0x800200000000000000,0),(0x200000000800000000000,0)]) (r2 := 0x20000090c22100080c900000000800) (m2 := 0x200000800200000800800000000800) (c2 := [(0x200000800000000800000000000800,0),(0x200000000800000000000,0)]) rfl rfl rfl ct_m6_32_102_8rl ct_m6_32_102_8rr
def t_m6_32_102_8 : CertTree := (B 0x52514e4c49423e36 60 t_m6_32_102_8l t_m6_32_102_8r)
theorem ct_m6_32_102_8 : v_m6_32_102_8 26 0x40000100000000000100000000 0x40000121821200000100000000 0x20080090c221860a4c908800200800 0x200800800000000000000000200800 [(0x200000800000000000000000000800,0),(0x800000000000000000000200000,0)] t_m6_32_102_8 = true :=
  verifyTree_B (Pr1 := 0x40000100000000000100000000) (Pc1 := 0x40000121821200000100000000) (rem1 := 0x20080090c221860a4c908800200800) (m1 := 0x200800800000000000000000200800) (c1 := [(0x200000800000000000000000000800,0),(0x800000000000000000000200000,0)]) (r2 := 0x20000090c221800a0c908000000800) (m2 := 0x200000800200800a00800000000800) (c2 := [(0x200000800000000800000000000800,0),(0x800200000000000000,0),(0x200000000800000000000,0)]) rfl rfl rfl ct_m6_32_102_8l ct_m6_32_102_8r
theorem ct_m6_32_102_8_k : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 80 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_32_102_8 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000100000000000100000000) (Pc2 := 0x40000121821200000100000000) (r2 := 0x304a0090c221860a4c908860224800) (m2 := 0) (c2 := []) (r3 := 0x20080090c221860a4c908800200800) (m3 := 0x200800800000000000000000200800) (c3 := [(0x200000800000000000000000000800,0),(0x800000000000000000000200000,0)]) rfl rfl rfl ct_m6_32_102_8
def t_m6_32_102_9 : CertTree := (P 0x745c5956)
theorem ct_m6_32_102_9 : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 86 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_32_102_9 = true := by rfl
def t_m6_32_102_10 : CertTree := (B 0x6c69605d54514e4c4b4543423f3d 50 (P 0x5b3a) (B 0x6f3a 72 (P 0x46) (P 0x6e)))
theorem ct_m6_32_102_10 : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 87 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_32_102_10 = true := by rfl
private abbrev v_m6_32_102_11 := verifyTree (-6) (128) 32 102 10 true (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_32_102_11l : CertTree := (P 0x5a5552504e4844)
theorem ct_m6_32_102_11l : v_m6_32_102_11 25 0x40100000001000000100000000 0x40108121821204000100000000 0x20080080832586084c908020000800 0x200800000200800000800000000800 [(0x200800000800000000000,0),(0x200800000000000000000000000800,0)] t_m6_32_102_11l = true :=
  verifyTree_P (Pr1 := 0x40100000001000000100000000) (Pc1 := 0x40108121821204000100000000) (rem1 := 0x20080080832586080c908020000800) (m1 := 0x200800000200800000800000000800) (c1 := [(0x200800000800000000000,0),(0x200800000000000000000000000800,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m6_32_102_11rl : CertTree := D
theorem ct_m6_32_102_11rl : v_m6_32_102_11 24 0x40100000800000000100000000 0x40108121820204000100000000 0x20080080832586080c900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rl = true := by rfl
def t_m6_32_102_11rrl : CertTree := (P 0x41)
theorem ct_m6_32_102_11rrl : v_m6_32_102_11 23 0x40100000000200000100000000 0x40108121020204000100000000 0x200800808325860808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrl = true := by rfl
def t_m6_32_102_11rrrl : CertTree := D
theorem ct_m6_32_102_11rrrl : v_m6_32_102_11 22 0x40108000000000000100000000 0x40108121020004000100000000 0x200800808324860808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrl = true := by rfl
def t_m6_32_102_11rrrrl : CertTree := D
theorem ct_m6_32_102_11rrrrl : v_m6_32_102_11 21 0x40100020000000000100000000 0x40100121020004000100000000 0x200800808324820808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrrl = true := by rfl
def t_m6_32_102_11rrrrrl : CertTree := (B 0x6749433f 50 D (B 0x30 80 D (B 0x34 72 (K 0x463c) (K 0x463c))))
theorem ct_m6_32_102_11rrrrrl : v_m6_32_102_11 20 0x40100000020000000100000000 0x40100101020004000100000000 0x200800808324820808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrrrl = true := by rfl
def t_m6_32_102_11rrrrrrl : CertTree := (B 0x60503c 50 (B 0x5230 80 (K 0x4e34) (K 0x4e34)) (B 0x5230 80 (K 0x4e34) (K 0x4e34)))
theorem ct_m6_32_102_11rrrrrrl : v_m6_32_102_11 19 0x40100001000000000100000000 0x40100101000004000100000000 0x200800808220820808800020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrrrrl = true := by rfl
def t_m6_32_102_11rrrrrrr : CertTree := (B 0x60503c 50 (B 0x5230 80 (K 0x4e34) (K 0x4e34)) (B 0x5230 80 (K 0x4e34) (K 0x4e34)))
theorem ct_m6_32_102_11rrrrrrr : v_m6_32_102_11 19 0x40100000000000000100000000 0x40100100000004000100000000 0x200800808220820808800020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrrrrr = true := by rfl
def t_m6_32_102_11rrrrrr : CertTree := (B 0x49433f 72 t_m6_32_102_11rrrrrrl t_m6_32_102_11rrrrrrr)
theorem ct_m6_32_102_11rrrrrr : v_m6_32_102_11 20 0x40100000000000000100000000 0x40100101000004000100000000 0x200800808324820808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrrrr = true :=
  verifyTree_B (Pr1 := 0x40100000000000000100000000) (Pc1 := 0x40100101000004000100000000) (rem1 := 0x200800808324820808900020000800) (m1 := 0x200800000200800000800000000800) (c1 := [(0x200800000200800000800000000800,0)]) (r2 := 0x200800808220820808800020000800) (m2 := 0x200800000200800000800000000800) (c2 := [(0x200800000200800000800000000800,0)]) rfl rfl rfl ct_m6_32_102_11rrrrrrl ct_m6_32_102_11rrrrrrr
def t_m6_32_102_11rrrrr : CertTree := (B 0 65 t_m6_32_102_11rrrrrl t_m6_32_102_11rrrrrr)
theorem ct_m6_32_102_11rrrrr : v_m6_32_102_11 21 0x40100000000000000100000000 0x40100101020004000100000000 0x200800808324820808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrrr = true :=
  verifyTree_B (Pr1 := 0x40100000000000000100000000) (Pc1 := 0x40100101020004000100000000) (rem1 := 0x200800808324820808900020000800) (m1 := 0x200800000200800000800000000800) (c1 := [(0x200800000200800000800000000800,0)]) (r2 := 0x200800808324820808900020000800) (m2 := 0x200800000200800000800000000800) (c2 := [(0x200800000200800000800000000800,0)]) rfl rfl rfl ct_m6_32_102_11rrrrrl ct_m6_32_102_11rrrrrr
def t_m6_32_102_11rrrr : CertTree := (B 0x51 77 t_m6_32_102_11rrrrl t_m6_32_102_11rrrrr)
theorem ct_m6_32_102_11rrrr : v_m6_32_102_11 22 0x40100000000000000100000000 0x40100121020004000100000000 0x200800808324860808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrrr = true :=
  verifyTree_B (Pr1 := 0x40100000000000000100000000) (Pc1 := 0x40100121020004000100000000) (rem1 := 0x200800808324860808900020000800) (m1 := 0x200800000200800000800000000800) (c1 := [(0x200800000200800000800000000800,0)]) (r2 := 0x200800808324820808900020000800) (m2 := 0x200800000200800000800000000800) (c2 := [(0x200800000200800000800000000800,0)]) rfl rfl rfl ct_m6_32_102_11rrrrl ct_m6_32_102_11rrrrr
def t_m6_32_102_11rrr : CertTree := (B 0x65 87 t_m6_32_102_11rrrl t_m6_32_102_11rrrr)
theorem ct_m6_32_102_11rrr : v_m6_32_102_11 23 0x40100000000000000100000000 0x40108121020004000100000000 0x200800808325860808900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rrr = true :=
  verifyTree_B (Pr1 := 0x40100000000000000100000000) (Pc1 := 0x40108121020004000100000000) (rem1 := 0x200800808325860808900020000800) (m1 := 0x200800000200800000800000000800) (c1 := [(0x200800000200800000800000000800,0)]) (r2 := 0x200800808324860808900020000800) (m2 := 0x200800000200800000800000000800) (c2 := [(0x200800000200800000800000000800,0)]) rfl rfl rfl ct_m6_32_102_11rrrl ct_m6_32_102_11rrrr
def t_m6_32_102_11rr : CertTree := (B 0x45 57 t_m6_32_102_11rrl t_m6_32_102_11rrr)
theorem ct_m6_32_102_11rr : v_m6_32_102_11 24 0x40100000000000000100000000 0x40108121020204000100000000 0x20080080832586080c900020000800 0x200800000200800000800000000800 [(0x200800000200800000800000000800,0)] t_m6_32_102_11rr = true :=
  verifyTree_B (Pr1 := 0x40100000000000000100000000) (Pc1 := 0x40108121020204000100000000) (rem1 := 0x20080080832586080c900020000800) (m1 := 0x200800000200800000800000000800) (c1 := [(0x200800000200800000800000000800,0)]) (r2 := 0x200800808325860808900020000800) (m2 := 0x200800000200800000800000000800) (c2 := [(0x200800000200800000800000000800,0)]) rfl rfl rfl ct_m6_32_102_11rrl ct_m6_32_102_11rrr
def t_m6_32_102_11r : CertTree := (B 0x5a5344 71 t_m6_32_102_11rl t_m6_32_102_11rr)
theorem ct_m6_32_102_11r : v_m6_32_102_11 25 0x40100000000000000100000000 0x40108121820204000100000000 0x20080080832586084c908020000800 0x200800000200800000800000000800 [(0x200800000800000000000,0),(0x200800000000000000000000000800,0)] t_m6_32_102_11r = true :=
  verifyTree_B (Pr1 := 0x40100000000000000100000000) (Pc1 := 0x40108121820204000100000000) (rem1 := 0x20080080832586084c908020000800) (m1 := 0x200800000200800000800000000800) (c1 := [(0x200800000800000000000,0),(0x200800000000000000000000000800,0)]) (r2 := 0x20080080832586080c900020000800) (m2 := 0x200800000200800000800000000800) (c2 := [(0x200800000200800000800000000800,0)]) rfl rfl rfl ct_m6_32_102_11rl ct_m6_32_102_11rr
def t_m6_32_102_11 : CertTree := (B 0xa056423632312a 60 t_m6_32_102_11l t_m6_32_102_11r)
theorem ct_m6_32_102_11 : v_m6_32_102_11 26 0x40100000000000000100000000 0x40108121821204000100000000 0x200a00808325860a4c908860200800 0x200000000000000000000000000800 [(0x200000000000000000000000000800,0)] t_m6_32_102_11 = true :=
  verifyTree_B (Pr1 := 0x40100000000000000100000000) (Pc1 := 0x40108121821204000100000000) (rem1 := 0x200a00808325860a4c908860200800) (m1 := 0x200000000000000000000000000800) (c1 := [(0x200000000000000000000000000800,0)]) (r2 := 0x20080080832586084c908020000800) (m2 := 0x200800000200800000800000000800) (c2 := [(0x200800000800000000000,0),(0x200800000000000000000000000800,0)]) rfl rfl rfl ct_m6_32_102_11l ct_m6_32_102_11r
theorem ct_m6_32_102_11_k : checkOneKTree (-6) (128) 32 102 0x4010c121821204000900000000 0x40000000000000000100000000 0x304a0090c325860a4c908860224800 92 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_32_102_11 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40100000000000000100000000) (Pc2 := 0x40108121821204000100000000) (r2 := 0x304a00808325860a4c908860224800) (m2 := 0) (c2 := []) (r3 := 0x200a00808325860a4c908860200800) (m3 := 0x200000000000000000000000000800) (c3 := [(0x200000000000000000000000000800,0)]) rfl rfl rfl ct_m6_32_102_11
def hp1Cert_m6_32_102 : List CertTree := [t_m6_32_102_0,t_m6_32_102_1,t_m6_32_102_2,t_m6_32_102_3,t_m6_32_102_4,t_m6_32_102_5,t_m6_32_102_6,t_m6_32_102_7,t_m6_32_102_8,t_m6_32_102_9,t_m6_32_102_10,t_m6_32_102_11]

theorem checkHp1_m6_32_102 : checkKAll (-6) (128) 32 102 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 102)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_102 = true := by
  have hPc : (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 102)) = 0x4010c121821204000900000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) = 0x40000000000000000100000000 := by rfl
  have hRem : (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 102)) (-6))))) = 0x304a0090c325860a4c908860224800 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m6_32_102
  refine checkKAll_of_dirs (cs1 := [t_m6_32_102_5,t_m6_32_102_6,t_m6_32_102_7,t_m6_32_102_8,t_m6_32_102_9,t_m6_32_102_10,t_m6_32_102_11]) (aBits := [35,50,57,60,65]) (bBits := [71,72,77,80,86,87,92]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m6_32_102_0_k ?_; refine checkKDirList_cons_tree ct_m6_32_102_1_k ?_; refine checkKDirList_cons_tree ct_m6_32_102_2 ?_; refine checkKDirList_cons_tree ct_m6_32_102_3 ?_; refine checkKDirList_cons_tree ct_m6_32_102_4_k ?_; rfl
  · refine checkKDirList_cons_tree ct_m6_32_102_5_k ?_; refine checkKDirList_cons_tree ct_m6_32_102_6_k ?_; refine checkKDirList_cons_tree ct_m6_32_102_7 ?_; refine checkKDirList_cons_tree ct_m6_32_102_8_k ?_; refine checkKDirList_cons_tree ct_m6_32_102_9 ?_; refine checkKDirList_cons_tree ct_m6_32_102_10 ?_; refine checkKDirList_cons_tree ct_m6_32_102_11_k ?_; rfl

def hp1Cert_m6_32_116 : List CertTree :=
[(B 0x564b494743403e3d3c3b3a38 50 (P 0x4c) (B 0x46 57 (P 0x554f4d) (B 0 60 (P 0x5550) (B 0 102 (P 0x4c42) D)))),(B 0x4b4947 60 (P 0x50) D),(B 0x5e4b47464342 60 (P 0x44) D),(P 0x564b49474543)]

theorem checkHp1_m6_32_116 : checkKAll (-6) (142) 32 116 (Nat.land 0x10004010c121821204000900020800 (rangeMask 32 116)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 116)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_32_116 = true := by rfl

def hp0Cert_m6_32 : List (List CertTree) := [hp1Cert_m6_32_60,hp1Cert_m6_32_65,hp1Cert_m6_32_71,hp1Cert_m6_32_72,hp1Cert_m6_32_77,hp1Cert_m6_32_80,hp1Cert_m6_32_86,hp1Cert_m6_32_87,hp1Cert_m6_32_92,hp1Cert_m6_32_102,hp1Cert_m6_32_116]

theorem checkHp0_m6_32 : checkHp0Cert (-6) 0x10004010c121821204000900020800 32 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [35,50,57,60,65,71,72,77,80,86,87,92,102,116] hp0Cert_m6_32 = true := by
  unfold hp0Cert_m6_32
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_32_116 ?_
  rfl

def hp1Cert_m6_35_60 : List CertTree :=
[(K 0x625b58575554524f4c4b),(P 0x6c6b6962605f5e575552514f4b484645)]

theorem checkHp1_m6_35_60 : checkKAll (-6) (89) 35 60 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 60)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 60)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_60 = true := by rfl

def hp1Cert_m6_35_65 : List CertTree :=
[(P 0x62565453524f4d4c4b46454340)]

theorem checkHp1_m6_35_65 : checkKAll (-6) (94) 35 65 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 65)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 65)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_65 = true := by rfl

def hp1Cert_m6_35_71 : List CertTree :=
[]

theorem checkHp1_m6_35_71 : checkKAll (-6) (100) 35 71 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 71)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_71 = true := by rfl

def hp1Cert_m6_35_72 : List CertTree :=
[(P 0x9e9d8f8874727069686357524b4946),(B 0x82716b63605652514f4d4c49 60 (P 0x4b) D),(B 0x878274716d6b68605d51494743403f3c3a 60 (P 0x4c4b4542) D)]

theorem checkHp1_m6_35_72 : checkKAll (-6) (101) 35 72 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 72)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_72 = true := by rfl

def hp1Cert_m6_35_77 : List CertTree :=
[(B 0x6a6361524e4c4a49 60 (B 0x5d 57 D (K 0)) D),(B 0x6c5f5e 57 D (K 0)),(P 0x887e71706a635e54524c4a),(P 0x8381706f6d6a656362605e5b514c4a454140)]

theorem checkHp1_m6_35_77 : checkKAll (-6) (106) 35 77 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 77)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 77)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_77 = true := by rfl

def hp1Cert_m6_35_80 : List CertTree :=
[(B 0x716e6a5c5b544f47464543403e 60 (B 0x5d4e443f 57 D (K 0)) D),(B 0x6f69534f444340 50 (P 0x6c) (B 0 57 D (K 0))),(B 0x716e6a5c5b544f47464543403e 60 (P 0x5d534e443f) D),(B 0x6da36b61605e5c54524c4745433d3736 60 (P 0x4b) D),(B 0x62605c514947454342 60 (P 0x4b) D),(P 0x6d656362615e544c474543403e3d31)]

theorem checkHp1_m6_35_80 : checkKAll (-6) (109) 35 80 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 80)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 80)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_80 = true := by rfl

def hp1Cert_m6_35_86 : List CertTree :=
[(B 0x9a615c59544f4e4c4a49433f3a38 57 (P 0x3e) (P 0x6d635e45)),(P 0x42),(P 0x46433f),(P 0x6a695c59565554524f4e4c4a49433f3d3a38),(B 0x5d5c59524b4a49433f3a38 57 (P 0x3e) (P 0x4d)),(B 0x594a433a3834 60 (P 0x4241) D)]

theorem checkHp1_m6_35_86 : checkKAll (-6) (115) 35 86 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 86)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_86 = true := by rfl

def hp1Cert_m6_35_87 : List CertTree :=
[(B 0x726963605d58544f4e494240 57 (P 0x5a) (P 0x706a97915c)),(P 0x48),(B 0x726963605d58544f4e494240 60 (P 0x504c48) D),(P 0x8172706d6563605e5b5854514e4c4a494241403a),(B 0x91625f5c 60 (P 0x6b69) D),(B 0x975c5b59565451 60 (P 0x6f67) D)]

theorem checkHp1_m6_35_87 : checkKAll (-6) (116) 35 87 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 87)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 87)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_87 = true := by rfl

def hp1Cert_m6_35_92 : List CertTree :=
[(B 0x5e565453453b363231 60 (P 0x57504f4e49413f3a38) D),(P 0x5756544b4542413f),(P 0x6a67636158565453524f4e494644403f3d),(B 0xa76056473f3c 60 (P 0x57504b44) D),(B 0x9a706d63615e5b5654534f453b363231 60 (P 0x38) D),(B 0x322d 60 (B 0xada170686257483b 57 (P 0x3835) (P 0x563a38)) D),(B 0x9c9b665654534f4e4944423b3632302e 60 (P 0x6862) D)]

theorem checkHp1_m6_35_92 : checkKAll (-6) (121) 35 92 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 92)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_92 = true := by rfl

def t_m6_35_102_0 : CertTree := (B 0xa36f60544f4e4542403f3c3a 71 (P 0x47) (B 0x6c5d4c 60 (P 0x50) (B 0 77 (P 0x41) (B 0 86 (P 0x38) (B 0 65 (B 0x7263 72 (P 0x46) (P 0x6b)) (B 0 72 (P 0x726b63) (B 0x63a672 57 D (B 0 80 (P 0x3e) (P 0x5c)))))))))
theorem ct_m6_35_102_0 : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 50 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_35_102_0 = true := by rfl
def t_m6_35_102_1 : CertTree := (P 0x4d4c43423e)
theorem ct_m6_35_102_1 : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 57 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_35_102_1 = true := by rfl
def t_m6_35_102_2 : CertTree := (P 0xa1a06f605a57534241)
theorem ct_m6_35_102_2 : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 60 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_35_102_2 = true := by rfl
private abbrev v_m6_35_102_3 := verifyTree (-6) (131) 35 102 30 false (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_35_102_3l : CertTree := D
theorem ct_m6_35_102_3l : v_m6_35_102_3 25 0x40000000020004000800000000 0x40008120021204000800000000 0x20000010832504024c108000004000 0x200000100224000244008000004000 [(0x20000040000000000000,0),(0x4000200000000000000,0),(0x200000004000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)] t_m6_35_102_3l = true := by rfl
def t_m6_35_102_3rl : CertTree := (P 0x6958)
theorem ct_m6_35_102_3rl : v_m6_35_102_3 24 0x40000000021000000800000000 0x40000120021200000800000000 0x200000100301000004108000004000 0x200000100300000004108000004000 [(0x200000000300000004100000004000,0),(0x100000000000008000000000,0)] t_m6_35_102_3rl = true := by rfl
def t_m6_35_102_3rr : CertTree := (B 0x58 57 D (K 0x4e))
theorem ct_m6_35_102_3rr : v_m6_35_102_3 24 0x40000000020000000800000000 0x40000120020200000800000000 0x200000100301000004108000004000 0x200000100300000004108000004000 [(0x200000000300000004100000004000,0),(0x100000000000008000000000,0)] t_m6_35_102_3rr = true := by rfl
def t_m6_35_102_3r : CertTree := (B 0x6aa6896e6b5d54 60 t_m6_35_102_3rl t_m6_35_102_3rr)
theorem ct_m6_35_102_3r : v_m6_35_102_3 25 0x40000000020000000800000000 0x40008120021200000800000000 0x20000010832504024c108000004000 0x200000100224000244008000004000 [(0x20000040000000000000,0),(0x4000200000000000000,0),(0x200000004000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)] t_m6_35_102_3r = true :=
  verifyTree_B (Pr1 := 0x40000000020000000800000000) (Pc1 := 0x40000120021200000800000000) (rem1 := 0x20000010832504024c108000004000) (m1 := 0x200000100224000244008000004000) (c1 := [(0x20000040000000000000,0),(0x4000200000000000000,0),(0x200000004000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)]) (r2 := 0x200000100301000004108000004000) (m2 := 0x200000100300000004108000004000) (c2 := [(0x200000000300000004100000004000,0),(0x100000000000008000000000,0)]) rfl rfl rfl ct_m6_35_102_3rl ct_m6_35_102_3rr
def t_m6_35_102_3 : CertTree := (B 0x60524f4d4c454240 50 t_m6_35_102_3l t_m6_35_102_3r)
theorem ct_m6_35_102_3 : v_m6_35_102_3 26 0x40000000020000000800000000 0x40008120021204000800000000 0x20420010c32584024c908004204000 0x204200100000000000008004204000 [(0x100000000000008000000000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)] t_m6_35_102_3 = true :=
  verifyTree_B (Pr1 := 0x40000000020000000800000000) (Pc1 := 0x40008120021204000800000000) (rem1 := 0x20420010c32584024c908004204000) (m1 := 0x204200100000000000008004204000) (c1 := [(0x100000000000008000000000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) (r2 := 0x20000010832504024c108000004000) (m2 := 0x200000100224000244008000004000) (c2 := [(0x20000040000000000000,0),(0x4000200000000000000,0),(0x200000004000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_m6_35_102_3l ct_m6_35_102_3r
theorem ct_m6_35_102_3_k : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 65 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) false t_m6_35_102_3 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000000020000000800000000) (Pc2 := 0x40008120021204000800000000) (r2 := 0x304a0090c32584024c908144224000) (m2 := 0) (c2 := []) (r3 := 0x20420010c32584024c908004204000) (m3 := 0x204200100000000000008004204000) (c3 := [(0x100000000000008000000000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_m6_35_102_3
def t_m6_35_102_4 : CertTree := (B 0xa070696865605e5951474642 57 (P 0x564e) (B 0x6d4e 50 D (X 0x54 (LeafCert.inLossNotExtra [14] [(50,[(-52,1)])] [50] [[(14,1),(50,2),(81,1),(86,1),(117,1)]]))))
theorem ct_m6_35_102_4 : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 71 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_35_102_4 = true := by rfl
private abbrev v_m6_35_102_5 := verifyTree (-6) (131) 35 102 30 true (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_35_102_5l : CertTree := (P 0x46)
theorem ct_m6_35_102_5l : v_m6_35_102_5 25 0x40000001000200000800000000 0x40008121801204000800000000 0x20000010c324020a4c108000004000 0x200000100024000240008000004000 [(0x4000200000000000000,0),(0x20000040000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)] t_m6_35_102_5l = true := by rfl
def t_m6_35_102_5rl : CertTree := (P 0x69584540)
theorem ct_m6_35_102_5rl : v_m6_35_102_5 24 0x40000001001000000800000000 0x40008021801004000800000000 0x20000010c20002000c008000004000 0x200000108000000008008000004000 [(0x200000008000000008000000004000,0),(0x100000000000008000000000,0)] t_m6_35_102_5rl = true := by rfl
def t_m6_35_102_5rr : CertTree := (B 0x6a58 50 D (B 0x54 71 (X 0x40 (LeafCert.inLossNotExtra [14] [(50,[(-52,1)])] [50] [[(14,1),(50,2),(51,1),(81,1),(86,1),(87,1),(117,1)]])) (K 0x4540)))
theorem ct_m6_35_102_5rr : v_m6_35_102_5 24 0x40000001000000000800000000 0x40008021800004000800000000 0x20000010c20002000c008000004000 0x200000108000000008008000004000 [(0x200000008000000008000000004000,0),(0x100000000000008000000000,0)] t_m6_35_102_5rr = true := by rfl
def t_m6_35_102_5r : CertTree := (B 0xa68f85818071 60 t_m6_35_102_5rl t_m6_35_102_5rr)
theorem ct_m6_35_102_5r : v_m6_35_102_5 25 0x40000001000000000800000000 0x40008121801004000800000000 0x20000010c324020a4c108000004000 0x200000100024000240008000004000 [(0x4000200000000000000,0),(0x20000040000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)] t_m6_35_102_5r = true :=
  verifyTree_B (Pr1 := 0x40000001000000000800000000) (Pc1 := 0x40008021801004000800000000) (rem1 := 0x20000010c324020a4c108000004000) (m1 := 0x200000100024000240008000004000) (c1 := [(0x4000200000000000000,0),(0x20000040000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)]) (r2 := 0x20000010c20002000c008000004000) (m2 := 0x200000108000000008008000004000) (c2 := [(0x200000008000000008000000004000,0),(0x100000000000008000000000,0)]) rfl rfl rfl ct_m6_35_102_5rl ct_m6_35_102_5rr
def t_m6_35_102_5 : CertTree := (B 0xa0605a524d42 57 t_m6_35_102_5l t_m6_35_102_5r)
theorem ct_m6_35_102_5 : v_m6_35_102_5 26 0x40000001000000000800000000 0x40008121801204000800000000 0x20420010c324820a4c908004204000 0x204200100000000000008004204000 [(0x100000000000008000000000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)] t_m6_35_102_5 = true :=
  verifyTree_B (Pr1 := 0x40000001000000000800000000) (Pc1 := 0x40008121801204000800000000) (rem1 := 0x20420010c324820a4c908004204000) (m1 := 0x204200100000000000008004204000) (c1 := [(0x100000000000008000000000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) (r2 := 0x20000010c324020a4c108000004000) (m2 := 0x200000100024000240008000004000) (c2 := [(0x4000200000000000000,0),(0x20000040000000000000,0),(0x100000000000008000000000,0),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_m6_35_102_5l ct_m6_35_102_5r
theorem ct_m6_35_102_5_k : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 72 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_35_102_5 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000001000000000800000000) (Pc2 := 0x40008121801204000800000000) (r2 := 0x304a0090c324820a4c908144224000) (m2 := 0) (c2 := []) (r3 := 0x20420010c324820a4c908004204000) (m3 := 0x204200100000000000008004204000) (c3 := [(0x100000000000008000000000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0),(0x200000000000000000000000004000,0)]) rfl rfl rfl ct_m6_35_102_5
def t_m6_35_102_6 : CertTree := (P 0x6f6d6965605e57534c45424140)
theorem ct_m6_35_102_6 : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 77 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_35_102_6 = true := by rfl
private abbrev v_m6_35_102_7 := verifyTree (-6) (131) 35 102 22 true (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_35_102_7l : CertTree := (P 0x5d544f4e49)
theorem ct_m6_35_102_7l : v_m6_35_102_7 25 0x40000100000004000800000000 0x40008121821004000800000000 0x20000090c22006084c108000004000 0x200000800020000040000000004000 [(0x20000040000000000000,0),(0x200000800000000000000000004000,0)] t_m6_35_102_7l = true := by rfl
def t_m6_35_102_7rl : CertTree := D
theorem ct_m6_35_102_7rl : v_m6_35_102_7 24 0x40000100020000000800000000 0x40000121821000000800000000 0x20000090c22006084c108000004000 0x200000800020060840000000004000 [(0x60000000000000000,0),(0x200000800000000800000000004000,0),(0x20000040000000000000,0)] t_m6_35_102_7rl = true := by rfl
def t_m6_35_102_7rrl : CertTree := (P 0x747050)
theorem ct_m6_35_102_7rrl : v_m6_35_102_7 23 0x40000100001000000800000000 0x40000121801000000800000000 0x20000090c22000084c008000004000 0x200000800220000840000000004000 [(0x200000800200000800000000004000,0),(0x20000040000000000000,0)] t_m6_35_102_7rrl = true := by rfl
def t_m6_35_102_7rrr : CertTree := (B 0x50 77 (P 0x4b45403a) (B 0x5f3a 72 (B 0x463f 71 (X 0x40 (LeafCert.inLossNotExtra [14] [(50,[(-52,1)])] [50] [[(14,1),(50,2),(51,1),(59,1),(81,1),(86,1),(87,1),(95,1),(117,1)]])) (K 0x4540)) (B 0x463f 71 (X 0x40 (LeafCert.inLossNotExtra [14] [(50,[(-52,1)])] [50] [[(14,1),(50,2),(59,1),(81,1),(86,1),(95,1),(117,1)]])) (K 0x4540))))
theorem ct_m6_35_102_7rrr : v_m6_35_102_7 23 0x40000100000000000800000000 0x40000121800000000800000000 0x20000090c22000084c008000004000 0x200000800220000840000000004000 [(0x200000800200000800000000004000,0),(0x20000040000000000000,0)] t_m6_35_102_7rrr = true := by rfl
def t_m6_35_102_7rr : CertTree := (B 0x726b55 60 t_m6_35_102_7rrl t_m6_35_102_7rrr)
theorem ct_m6_35_102_7rr : v_m6_35_102_7 24 0x40000100000000000800000000 0x40000121801000000800000000 0x20000090c22006084c108000004000 0x200000800020060840000000004000 [(0x60000000000000000,0),(0x200000800000000800000000004000,0),(0x20000040000000000000,0)] t_m6_35_102_7rr = true :=
  verifyTree_B (Pr1 := 0x40000100000000000800000000) (Pc1 := 0x40000121801000000800000000) (rem1 := 0x20000090c22006084c108000004000) (m1 := 0x200000800020060840000000004000) (c1 := [(0x60000000000000000,0),(0x200000800000000800000000004000,0),(0x20000040000000000000,0)]) (r2 := 0x20000090c22000084c008000004000) (m2 := 0x200000800220000840000000004000) (c2 := [(0x200000800200000800000000004000,0),(0x20000040000000000000,0)]) rfl rfl rfl ct_m6_35_102_7rrl ct_m6_35_102_7rrr
def t_m6_35_102_7r : CertTree := (B 0x544e 65 t_m6_35_102_7rl t_m6_35_102_7rr)
theorem ct_m6_35_102_7r : v_m6_35_102_7 25 0x40000100000000000800000000 0x40008121821000000800000000 0x20000090c22006084c108000004000 0x200000800020000040000000004000 [(0x20000040000000000000,0),(0x200000800000000000000000004000,0)] t_m6_35_102_7r = true :=
  verifyTree_B (Pr1 := 0x40000100000000000800000000) (Pc1 := 0x40000121821000000800000000) (rem1 := 0x20000090c22006084c108000004000) (m1 := 0x200000800020000040000000004000) (c1 := [(0x20000040000000000000,0),(0x200000800000000000000000004000,0)]) (r2 := 0x20000090c22006084c108000004000) (m2 := 0x200000800020060840000000004000) (c2 := [(0x60000000000000000,0),(0x200000800000000800000000004000,0),(0x20000040000000000000,0)]) rfl rfl rfl ct_m6_35_102_7rl ct_m6_35_102_7rr
def t_m6_35_102_7 : CertTree := (B 0x71605a4c43423e 50 t_m6_35_102_7l t_m6_35_102_7r)
theorem ct_m6_35_102_7 : v_m6_35_102_7 26 0x40000100000000000800000000 0x40008121821004000800000000 0x20420090c221860a4c908004204000 0x204200800000000000000004204000 [(0x200000800000000000000000004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_m6_35_102_7 = true :=
  verifyTree_B (Pr1 := 0x40000100000000000800000000) (Pc1 := 0x40008121821004000800000000) (rem1 := 0x20420090c221860a4c908004204000) (m1 := 0x204200800000000000000004204000) (c1 := [(0x200000800000000000000000004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20000090c22006084c108000004000) (m2 := 0x200000800020000040000000004000) (c2 := [(0x20000040000000000000,0),(0x200000800000000000000000004000,0)]) rfl rfl rfl ct_m6_35_102_7l ct_m6_35_102_7r
theorem ct_m6_35_102_7_k : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 80 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_35_102_7 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40000100000000000800000000) (Pc2 := 0x40008121821004000800000000) (r2 := 0x304a0090c221860a4c908144224000) (m2 := 0) (c2 := []) (r3 := 0x20420090c221860a4c908004204000) (m3 := 0x204200800000000000000004204000) (c3 := [(0x200000800000000000000000004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_m6_35_102_7
def t_m6_35_102_8 : CertTree := (P 0x5a59413d3833)
theorem ct_m6_35_102_8 : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 86 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_35_102_8 = true := by rfl
def t_m6_35_102_9 : CertTree := (B 0xa36f60544f4e4542403f3c3a 71 (P 0x47) (B 0x6c5d4c 60 (P 0x50) (B 0 77 (P 0x41) (B 0 86 (P 0x38) (B 0 65 (B 0x7263 72 (P 0x6b) (P 0x46)) (B 0 72 (P 0xa66b63) (P 0x6b6346)))))))
theorem ct_m6_35_102_9 : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 87 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_35_102_9 = true := by rfl
private abbrev v_m6_35_102_10 := verifyTree (-6) (131) 35 102 10 true (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) 
def t_m6_35_102_10l : CertTree := (P 0x6844)
theorem ct_m6_35_102_10l : v_m6_35_102_10 25 0x40100000001000000800000000 0x40108121821204000800000000 0x20080080832186084c108000004000 0x200800000020800040000000004000 [(0x200800000000800000000000004000,0),(0x20000040000000000000,0)] t_m6_35_102_10l = true := by rfl
def t_m6_35_102_10rl : CertTree := D
theorem ct_m6_35_102_10rl : v_m6_35_102_10 24 0x40100000800000000800000000 0x40108121820204000800000000 0x20080080830186080c100000004000 0x200800000000800000000000004000 [(0x200800000000800000000000004000,0)] t_m6_35_102_10rl = true := by rfl
def t_m6_35_102_10rrl : CertTree := (P 0x41)
theorem ct_m6_35_102_10rrl : v_m6_35_102_10 23 0x40100000000200000800000000 0x40108121020204000800000000 0x20080080830186080c100000004000 0x200800000200800004000000004000 [(0x200800000200800004000000004000,0)] t_m6_35_102_10rrl = true := by rfl
def t_m6_35_102_10rrr : CertTree := (B 0x65 50 D (B 0 77 D (B 0x5e 87 D (B 0x54 65 (B 0x6d49 80 D (B 0x37 72 (K 0x463f) (K 0x463f))) (B 0x6d49 72 (B 0x463f 80 (K 0x4e37) (K 0x4e37)) (B 0x463f 80 (K 0x4e37) (K 0x4e37)))))))
theorem ct_m6_35_102_10rrr : v_m6_35_102_10 23 0x40100000000000000800000000 0x40108121020004000800000000 0x20080080830186080c100000004000 0x200800000200800004000000004000 [(0x200800000200800004000000004000,0)] t_m6_35_102_10rrr = true := by rfl
def t_m6_35_102_10rr : CertTree := (B 0x4f45 57 t_m6_35_102_10rrl t_m6_35_102_10rrr)
theorem ct_m6_35_102_10rr : v_m6_35_102_10 24 0x40100000000000000800000000 0x40108121020204000800000000 0x20080080830186080c100000004000 0x200800000000800000000000004000 [(0x200800000000800000000000004000,0)] t_m6_35_102_10rr = true :=
  verifyTree_B (Pr1 := 0x40100000000000000800000000) (Pc1 := 0x40108121020204000800000000) (rem1 := 0x20080080830186080c100000004000) (m1 := 0x200800000000800000000000004000) (c1 := [(0x200800000000800000000000004000,0)]) (r2 := 0x20080080830186080c100000004000) (m2 := 0x200800000200800004000000004000) (c2 := [(0x200800000200800004000000004000,0)]) rfl rfl rfl ct_m6_35_102_10rrl ct_m6_35_102_10rrr
def t_m6_35_102_10r : CertTree := (B 0x5344 71 t_m6_35_102_10rl t_m6_35_102_10rr)
theorem ct_m6_35_102_10r : v_m6_35_102_10 25 0x40100000000000000800000000 0x40108121820204000800000000 0x20080080832186084c108000004000 0x200800000020800040000000004000 [(0x200800000000800000000000004000,0),(0x20000040000000000000,0)] t_m6_35_102_10r = true :=
  verifyTree_B (Pr1 := 0x40100000000000000800000000) (Pc1 := 0x40108121820204000800000000) (rem1 := 0x20080080832186084c108000004000) (m1 := 0x200800000020800040000000004000) (c1 := [(0x200800000000800000000000004000,0),(0x20000040000000000000,0)]) (r2 := 0x20080080830186080c100000004000) (m2 := 0x200800000000800000000000004000) (c2 := [(0x200800000000800000000000004000,0)]) rfl rfl rfl ct_m6_35_102_10rl ct_m6_35_102_10rr
def t_m6_35_102_10 : CertTree := (B 0xa092666056423332312d 60 t_m6_35_102_10l t_m6_35_102_10r)
theorem ct_m6_35_102_10 : v_m6_35_102_10 26 0x40100000000000000800000000 0x40108121821204000800000000 0x204a00808325860a4c908144204000 0x204800000000000000000000204000 [(0x200800000000000000000000004000,0),(0x4000000000000000000000200000,0)] t_m6_35_102_10 = true :=
  verifyTree_B (Pr1 := 0x40100000000000000800000000) (Pc1 := 0x40108121821204000800000000) (rem1 := 0x204a00808325860a4c908144204000) (m1 := 0x204800000000000000000000204000) (c1 := [(0x200800000000000000000000004000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x20080080832186084c108000004000) (m2 := 0x200800000020800040000000004000) (c2 := [(0x200800000000800000000000004000,0),(0x20000040000000000000,0)]) rfl rfl rfl ct_m6_35_102_10l ct_m6_35_102_10r
theorem ct_m6_35_102_10_k : checkOneKTree (-6) (131) 35 102 0x4010c121821204000800000000 0x40000000000000000800000000 0x304a0090c325860a4c908144224000 92 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) true t_m6_35_102_10 = true :=
  checkOneKTree_of_verify (Pr2 := 0x40100000000000000800000000) (Pc2 := 0x40108121821204000800000000) (r2 := 0x304a00808325860a4c908144224000) (m2 := 0) (c2 := []) (r3 := 0x204a00808325860a4c908144204000) (m3 := 0x204800000000000000000000204000) (c3 := [(0x200800000000000000000000004000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_m6_35_102_10
def hp1Cert_m6_35_102 : List CertTree := [t_m6_35_102_0,t_m6_35_102_1,t_m6_35_102_2,t_m6_35_102_3,t_m6_35_102_4,t_m6_35_102_5,t_m6_35_102_6,t_m6_35_102_7,t_m6_35_102_8,t_m6_35_102_9,t_m6_35_102_10]

theorem checkHp1_m6_35_102 : checkKAll (-6) (131) 35 102 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 102)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_102 = true := by
  have hPc : (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 102)) = 0x4010c121821204000800000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) = 0x40000000000000000800000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 102)) (-6))))) = 0x304a0090c325860a4c908144224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m6_35_102
  refine checkKAll_of_dirs (cs1 := [t_m6_35_102_4,t_m6_35_102_5,t_m6_35_102_6,t_m6_35_102_7,t_m6_35_102_8,t_m6_35_102_9,t_m6_35_102_10]) (aBits := [50,57,60,65]) (bBits := [71,72,77,80,86,87,92]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m6_35_102_0 ?_; refine checkKDirList_cons_tree ct_m6_35_102_1 ?_; refine checkKDirList_cons_tree ct_m6_35_102_2 ?_; refine checkKDirList_cons_tree ct_m6_35_102_3_k ?_; rfl
  · refine checkKDirList_cons_tree ct_m6_35_102_4 ?_; refine checkKDirList_cons_tree ct_m6_35_102_5_k ?_; refine checkKDirList_cons_tree ct_m6_35_102_6 ?_; refine checkKDirList_cons_tree ct_m6_35_102_7_k ?_; refine checkKDirList_cons_tree ct_m6_35_102_8 ?_; refine checkKDirList_cons_tree ct_m6_35_102_9 ?_; refine checkKDirList_cons_tree ct_m6_35_102_10_k ?_; rfl

def hp1Cert_m6_35_116 : List CertTree :=
[(P 0x55),(P 0x4e),(P 0x57504f4d4745403f3e3a),(P 0x584d4745403f3e3b),(B 0x4e4745403f3e3b3a3431 77 (P 0x614c49) (B 0x49 57 (B 0x5a4d4c35 71 (B 0 50 D (B 0x46 60 (P 0x50) (B 0 72 D (B 0 80 (B 0 87 D (B 0 92 D (K 0))) (P 0x5b))))) (P 0x69)) (P 0x9692625d4d)))]

theorem checkHp1_m6_35_116 : checkKAll (-6) (145) 35 116 (Nat.land 0x10004010c121821204000900020800 (rangeMask 35 116)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 116)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_35_116 = true := by rfl

def hp0Cert_m6_35 : List (List CertTree) := [hp1Cert_m6_35_60,hp1Cert_m6_35_65,hp1Cert_m6_35_71,hp1Cert_m6_35_72,hp1Cert_m6_35_77,hp1Cert_m6_35_80,hp1Cert_m6_35_86,hp1Cert_m6_35_87,hp1Cert_m6_35_92,hp1Cert_m6_35_102,hp1Cert_m6_35_116]

theorem checkHp0_m6_35 : checkHp0Cert (-6) 0x10004010c121821204000900020800 35 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [50,57,60,65,71,72,77,80,86,87,92,102,116] hp0Cert_m6_35 = true := by
  unfold hp0Cert_m6_35
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_35_116 ?_
  rfl

def hp1Cert_m6_50_60 : List CertTree :=
[(P 0x6d6c6b6a67636260)]

theorem checkHp1_m6_50_60 : checkKAll (-6) (104) 50 60 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 60)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 60)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 60)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_60 = true := by rfl

def hp1Cert_m6_50_65 : List CertTree :=
[(P 0x8a80716e6d6b655e53524f)]

theorem checkHp1_m6_50_65 : checkKAll (-6) (109) 50 65 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 65)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 65)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 65)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_65 = true := by rfl

def hp1Cert_m6_50_71 : List CertTree :=
[(P 0x5a)]

theorem checkHp1_m6_50_71 : checkKAll (-6) (115) 50 71 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 71)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 71)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 71)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_71 = true := by rfl

def hp1Cert_m6_50_72 : List CertTree :=
[(P 0x625f5c5b56),(P 0x686462605a5948),(P 0x635f5d5b56),(P 0x87827c726e6d6c6b696861545150)]

theorem checkHp1_m6_50_72 : checkKAll (-6) (116) 50 72 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 72)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 72)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 72)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_72 = true := by rfl

def hp1Cert_m6_50_77 : List CertTree :=
[(B 0x716b696362615c5b56544f4e4c4a45 60 D D),(B 0x745a5954484544 65 (P 0x67) (K 0)),(B 0x94907c726d6961544f4e4c4a49453f3d 60 (P 0x594841) D)]

theorem checkHp1_m6_50_77 : checkKAll (-6) (121) 50 77 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 77)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 77)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 77)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_77 = true := by rfl

def hp1Cert_m6_50_80 : List CertTree :=
[(B 0x71706f6b45 60 (P 0x534441) D),(B 0x6e64635a585453 65 (P 0x71) (K 0)),(B 0xa09d886e6b6a63615f5d5c5b55545249474645403e3c3a 60 (P 0x38) D),(B 0x726f605c5451 60 (P 0x5a5850) D),(B 0x906962614a433c3734 60 (P 0x59534f443d3b) D)]

theorem checkHp1_m6_50_80 : checkKAll (-6) (124) 50 80 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 80)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 80)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 80)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_80 = true := by rfl

def hp1Cert_m6_50_86 : List CertTree :=
[(B 0x6b45433d3c 60 (P 0x3b) D),(P 0x484541403b3a),(B 0x8e896f6961594c4a453a 60 (P 0x4841403b38) D)]

theorem checkHp1_m6_50_86 : checkKAll (-6) (130) 50 86 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 86)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 86)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 86)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_86 = true := by rfl

def hp1Cert_m6_50_87 : List CertTree :=
[(B 0x6f69514c43423e3c 60 (P 0x5244) D),(P 0x5957534f4944423c),(B 0x6e94726f6c6b6a69635e5b5451454240 60 (P 0x504b49) D),(B 0x695442 57 (P 0x6e67635d5c4f4e4d) (P 0x6e67635d5b4e4d)),(B 0x6f695d514743423e3c 60 (P 0x41) D),(B 0x6f6951423d3c33 60 (P 0x504a493b) D)]

theorem checkHp1_m6_50_87 : checkKAll (-6) (131) 50 87 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 87)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 87)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 87)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_87 = true := by rfl

def hp1Cert_m6_50_92 : List CertTree :=
[(P 0x63),(P 0x5a56544c45),(P 0x6a6966635e5d56534544403f3d)]

theorem checkHp1_m6_50_92 : checkKAll (-6) (136) 50 92 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 92)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 92)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_92 = true := by rfl

def hp1Cert_m6_50_102 : List CertTree :=
[(B 0x9162605c5a3e3c38 80 (B 0x6b 65 D (B 0 72 D (P 0x6c))) (P 0x8f71)),(P 0x68605a4c44423c3b),(P 0x6f6c63605b5a544f4e4c),(B 0x936a6963605e5d55544e4c49 60 (P 0x655b) (P 0x50)),(B 0x9e85826c605c5b544f4c47 60 (P 0x745a50) (B 0x5a50 65 D (B 0x55 77 (P 0x4b49) (K 0x49)))),(P 0x4b4a),(B 0x9e826c605c5b544f4c47 60 (P 0x705a50) (B 0x5f5a50 65 D (B 0x55 77 (P 0x4b49) (K 0x49)))),(P 0x6f6c6963605d5a544e4c),(B 0x605e5a54534c44423c3b 71 D (B 0x655b 65 D (B 0 77 D (B 0x6d 87 D (B 0x55 72 (B 0x7450 80 (K 0x4e46) (K 0x4e46)) (B 0x7450 80 (K 0x4e46) (K 0x4e46)))))))]

theorem checkHp1_m6_50_102 : checkKAll (-6) (146) 50 102 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 102)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 102)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 102)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_102 = true := by rfl

def hp1Cert_m6_50_116 : List CertTree :=
[(P 0x8f6256524f4e),(P 0x56)]

theorem checkHp1_m6_50_116 : checkKAll (-6) (160) 50 116 (Nat.land 0x10004010c121821204000900020800 (rangeMask 50 116)) (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 116)) (peelOutside (160) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 50) (Nat.shiftLeft 1 116)) (-6))))) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) hp1Cert_m6_50_116 = true := by rfl

def hp0Cert_m6_50 : List (List CertTree) := [hp1Cert_m6_50_60,hp1Cert_m6_50_65,hp1Cert_m6_50_71,hp1Cert_m6_50_72,hp1Cert_m6_50_77,hp1Cert_m6_50_80,hp1Cert_m6_50_86,hp1Cert_m6_50_87,hp1Cert_m6_50_92,hp1Cert_m6_50_102,hp1Cert_m6_50_116]

theorem checkHp0_m6_50 : checkHp0Cert (-6) 0x10004010c121821204000900020800 50 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [57,60,65,71,72,77,80,86,87,92,102,116] hp0Cert_m6_50 = true := by
  unfold hp0Cert_m6_50
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m6_50_116 ?_
  rfl

def hp0Cert_m6_57 : List (List CertTree) :=
[[],[(P 0x696867655a59535248)],[(P 0x575655535250)],[(P 0x897472716f6d6b69625e5c565553504844413e3d)],[(B 0xa07a74716f6e6b655f575653504d4744413e 65 (P 0x5e4b4943) (P 0x6c4b49)),(B 0x678f8d8c7d72716e6b6a65635655544d4b47 60 (P 0x49) D),(P 0x605d4e4d4b)],[(B 0x807d7472716e6b6865625f504d4a 77 (P 0x574f4c) (P 0x5d4f4c))],[(B 0x5143423e3c 60 (P 0x673a) D)],[(B 0x9795876866625f5c4d4441403e3d3b 80 (P 0x6f6e6b58) (B 0x6b58 71 (P 0x705a) (P 0x6f6e6d)))],[(P 0x6260),(P 0x60)],[(P 0x6259585655535250),(P 0x6c5e5d56),(B 0x6b65625c5652504d4c 71 D D),(P 0x716d),(P 0x625c5652)]]

theorem checkHp0_m6_57 : checkHp0Cert (-6) 0x10004010c121821204000900020800 57 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [60,65,71,72,77,80,86,87,92,102,116] hp0Cert_m6_57 = true := by rfl

def hp0Cert_m6_60 : List (List CertTree) :=
[[],[],[(P 0x696865646362605f5e564d),(P 0x6f6c6a65646362605f5e5d5a5958545351)],[(P 0x69676564635e5d5b594d4c4b4a49),(P 0x69676564635e5d5b594d4c4b4a49)],[(P 0x6c6b685f5e5b59),(P 0x746d6b676462615e5c5b51504544),(P 0x72706f6c6a6862605e5c),(P 0x6962615e5b595753504f4c)],[(B 0x918c88836a655c53a2978e7d7472706b686762564340 72 (P 0x44) (P 0x4d4b)),(P 0x47),(P 0x8e746c6a686564625c5b585655545352504f4d4a),(P 0x9a8c6e6d6c6b67655e5c57565553504943)],[(B 0x6d685649464441 72 (P 0x8e8582807471706e6b5d54) (P 0x6967656362605d54)),(P 0x5956514c49),(P 0x706d6c6a6865625e5c5b56524f4c47),(P 0x61604b4a),(P 0x706d6c6a6865625e5c5b5a564f4c47),(P 0x68654e4c454441)],[(B 0x6863625b594c454241 77 (P 0x57534b) (P 0x69534b)),(P 0x6f6967605f5953514c),(B 0x65605a5958524c 77 (P 0x4b) (P 0x706e5f53)),(P 0x72605e5c5b5a595855545350),(P 0x615d5b59),(P 0x926866604c)],[(B 0x685b594f 86 (P 0x625f5c585650) (B 0x5652 102 (P 0x626054) (B 0x6246 87 (P 0x6e6b53) (B 0x6b53 92 (B 0x7470 80 (P 0x4c) (P 0x58)) (P 0x7050))))),(P 0x68615c5a5956524f4d),(P 0x5e5856),(P 0x5f5955),(P 0x5c585652),(B 0x6863625e59544f4d47 86 (P 0x5650) (P 0x52))]]

theorem checkHp0_m6_60 : checkHp0Cert (-6) 0x10004010c121821204000900020800 60 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [65,71,72,77,80,86,87,92,102,116] hp0Cert_m6_60 = true := by rfl

def hp0Cert_m6_65 : List (List CertTree) :=
[[(B 0x8f71656360524d4c 80 (P 0x6a675c) (B 0x6b675c 77 (P 0x4b) (B 0x58 86 D (B 0 87 D (B 0 92 (K 0x5a49) (K 0x5a49)))))),(P 0x62615d5b57524c),(P 0x5f5e5d5c5b5a58),(P 0x5f5d5c5a58),(B 0x926d676663605d5b53504c 87 D (B 0x5f 80 D (B 0x72 77 D (K 0))))],[(P 0x5d)]]

theorem checkHp0_m6_65 : checkHp0Cert (-6) 0x10004010c121821204000900020800 65 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [71,72,77,80,86,87,92,102,116] hp0Cert_m6_65 = true := by rfl

def hp0Cert_m6_71 : List (List CertTree) :=
[[(B 0x716f696560514d4c4947 87 D (B 0x896b 92 D (B 0x4f 80 (K 0x5b4e) (B 0x5b4e 86 D (K 0))))),(B 0x9072716d696362605e51 87 D (B 0x55 92 D (K 0x4f))),(P 0x5c56),(P 0x5c56),(P 0x5a565150)],[(P 0x635e),(P 0x64)]]

theorem checkHp0_m6_71 : checkHp0Cert (-6) 0x10004010c121821204000900020800 71 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [72,77,80,86,87,92,102,116] hp0Cert_m6_71 = true := by rfl

def hp0Cert_m6_72 : List (List CertTree) :=
[[(B 0x6c6a6765605c5452 87 D (B 0 92 (K 0x5a50) (K 0x5a50))),(P 0x56),(B 0x6e6463605d5c5a5452 87 D (K 0))],[(P 0x64),(P 0x6b6a615f5c5b)]]

theorem checkHp0_m6_72 : checkHp0Cert (-6) 0x10004010c121821204000900020800 72 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [77,80,86,87,92,102,116] hp0Cert_m6_72 = true := by rfl

def hp0Cert_m6_77 : List (List CertTree) :=
[[(P 0x6261575554524f4e),(P 0x5c595754)],[(P 0x64)]]

theorem checkHp0_m6_77 : checkHp0Cert (-6) 0x10004010c121821204000900020800 77 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [80,86,87,92,102,116] hp0Cert_m6_77 = true := by rfl

def hp0Cert_m6_80 : List (List CertTree) :=
[[(P 0x5d5c5b),(K 0x72706e6a66605f5b)],[(B 0x7066635c 102 (P 0x5a) D),(P 0x62615c5b)]]

theorem checkHp0_m6_80 : checkHp0Cert (-6) 0x10004010c121821204000900020800 80 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [86,87,92,102,116] hp0Cert_m6_80 = true := by rfl

def hp0Cert_m6_86 : List (List CertTree) :=
[[(P 0x6361605e5d5c5b5a56)],[(P 0x6261)]]

theorem checkHp0_m6_86 : checkHp0Cert (-6) 0x10004010c121821204000900020800 86 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [87,92,102,116] hp0Cert_m6_86 = true := by rfl

def hp0Cert_m6_87 : List (List CertTree) :=
[[(P 0x696361605f5d5c5b)],[]]

theorem checkHp0_m6_87 : checkHp0Cert (-6) 0x10004010c121821204000900020800 87 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [92,102,116] hp0Cert_m6_87 = true := by rfl

def hp0Cert_m6_92 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m6_92 : checkHp0Cert (-6) 0x10004010c121821204000900020800 92 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [102,116] hp0Cert_m6_92 = true := by rfl

def hp0Cert_m6_102 : List (List CertTree) :=
[[]]

theorem checkHp0_m6_102 : checkHp0Cert (-6) 0x10004010c121821204000900020800 102 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [116] hp0Cert_m6_102 = true := by rfl

def hp0Cert_m6_116 : List (List CertTree) :=
[]

theorem checkHp0_m6_116 : checkHp0Cert (-6) 0x10004010c121821204000900020800 116 (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) [] hp0Cert_m6_116 = true := by rfl

def treeCert_m6 : List (List (List CertTree)) := [hp0Cert_m6_11,hp0Cert_m6_17,hp0Cert_m6_32,hp0Cert_m6_35,hp0Cert_m6_50,hp0Cert_m6_57,hp0Cert_m6_60,hp0Cert_m6_65,hp0Cert_m6_71,hp0Cert_m6_72,hp0Cert_m6_77,hp0Cert_m6_80,hp0Cert_m6_86,hp0Cert_m6_87,hp0Cert_m6_92,hp0Cert_m6_102,hp0Cert_m6_116]

theorem checkTree_m6 : checkForSCert (-6) (inExtraK0 (-6)) (inExtra (-6)) (inLoss (-6)) treeCert_m6 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-6 : Int))) = 0x10004010c121821204000900020800 := by rfl
  have hA : (Nat.land 0x10004010c121821204000900020800 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x10004010c121821204000900020800 = [11,17,32,35,50,57,60,65,71,72,77,80,86,87,92,102,116] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m6
  refine checkForSCertLoop_cons checkHp0_m6_11 ?_
  refine checkForSCertLoop_cons checkHp0_m6_17 ?_
  refine checkForSCertLoop_cons checkHp0_m6_32 ?_
  refine checkForSCertLoop_cons checkHp0_m6_35 ?_
  refine checkForSCertLoop_cons checkHp0_m6_50 ?_
  refine checkForSCertLoop_cons checkHp0_m6_57 ?_
  refine checkForSCertLoop_cons checkHp0_m6_60 ?_
  refine checkForSCertLoop_cons checkHp0_m6_65 ?_
  refine checkForSCertLoop_cons checkHp0_m6_71 ?_
  refine checkForSCertLoop_cons checkHp0_m6_72 ?_
  refine checkForSCertLoop_cons checkHp0_m6_77 ?_
  refine checkForSCertLoop_cons checkHp0_m6_80 ?_
  refine checkForSCertLoop_cons checkHp0_m6_86 ?_
  refine checkForSCertLoop_cons checkHp0_m6_87 ?_
  refine checkForSCertLoop_cons checkHp0_m6_92 ?_
  refine checkForSCertLoop_cons checkHp0_m6_102 ?_
  refine checkForSCertLoop_cons checkHp0_m6_116 ?_
  rfl

end Gk04
