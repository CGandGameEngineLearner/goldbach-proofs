import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p50_0_9 : List CertTree :=
[]

theorem checkHp1_p50_0_9 : checkKAll (50) (59) 0 9 (Nat.land 0x41200040041208201 (rangeMask 0 9)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_9 = true := by rfl

def hp1Cert_p50_0_15 : List CertTree :=
[(P 0x9a8e8d8b888785847f7e7c)]

theorem checkHp1_p50_0_15 : checkKAll (50) (65) 0 15 (Nat.land 0x41200040041208201 (rangeMask 0 15)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_15 = true := by rfl

def hp1Cert_p50_0_21 : List CertTree :=
[(P 0x8a88878482817f7c7b78),(B 0x918e8b88827f7c70 9 (P 0xa9a3a09d908d75) (P 0x8a8784817e7b72))]

theorem checkHp1_p50_0_21 : checkKAll (50) (71) 0 21 (Nat.land 0x41200040041208201 (rangeMask 0 21)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_21 = true := by rfl

def hp1Cert_p50_0_24 : List CertTree :=
[(P 0xa09c9a918e8d8b817f7e7c7876756f),(P 0x9c918e8d8b8a817f7e7c7b787675706f),(B 0x8e8b88827f7c706a69 15 (B 0x8778 9 (P 0x91908d8a816f6c) (P 0x817e7b6c)) (B 0x84786f 9 (X 0xa69a91816c LeafCert.inExtraK0) (P 0x87817b75726c)))]

theorem checkHp1_p50_0_24 : checkKAll (50) (74) 0 24 (Nat.land 0x41200040041208201 (rangeMask 0 24)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_24 = true := by rfl

def hp1Cert_p50_0_30 : List CertTree :=
[(P 0x8b88827f7c7b75),(P 0x908e8d8a88827f7c7b75),(P 0x8b88827f7c)]

theorem checkHp1_p50_0_30 : checkKAll (50) (80) 0 30 (Nat.land 0x41200040041208201 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_30 = true := by rfl

def hp1Cert_p50_0_42 : List CertTree :=
[(B 0x6d6a64615e 30 (B 0x9a9791908e8b8885827f7c7660 21 (P 0x7e) (P 0x7e)) (B 0x60 15 (P 0x878478c1af978e8b8885827f7c7673) (B 0x8e7563 21 (P 0x8785827f7c787669) (B 0x88a09f918b877869 24 (P 0x8d817f76) (P 0x7f7b726c))))),(P 0xb2918e8d8b8885827f7c767573706d64),(P 0x908e8a7f7c7b787675706d),(B 0x706a6461 15 (P 0x908e8d8b8885827f7c767363) (B 0x7f63 21 (P 0x9a908e8885827c766f69) (B 0x85756f69 24 (P 0xb28a88847c7666) (P 0x8e88827e7c78766c66))))]

theorem checkHp1_p50_0_42 : checkKAll (50) (92) 0 42 (Nat.land 0x41200040041208201 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_42 = true := by rfl

def hp1Cert_p50_0_57 : List CertTree :=
[(B 0x67615b55544f4e4c 30 (B 0x91c7a38e88827f73bab79a8b8576705e 21 (P 0x57) (B 0 42 (B 0x60 15 (P 0x51) (B 0 24 (X 0 LeafCert.inExtraK0) (P 0x5a))) (P 0x60))) (B 0x5d 21 (B 0x8b7c736a605e57 24 (P 0x9c9a9190817f) (P 0x9c9a907f)) (B 0x6a 15 (B 0xaf8b877873 24 (B 0x84c1b8a696908a817c 42 (K 0) (P 0x6d)) (P 0xa0918e8a85817e7c)) (B 0x91a8a38e8b8a878273 42 (P 0x6d645a51) (B 0xc68575 24 (X 0x7f7b765a LeafCert.inExtraK0) (P 0x7b726c635a)))))),(B 0x8b6764615e5b5554 21 (P 0x7c78767372706f6d605d57) (B 0xc78a6f 30 (P 0x8e827e7573706c6966) (P 0x918e827875737069))),(B 0x73706a6761 30 (P 0x767566) (B 0xac9a8b7e7c 15 (P 0x8d) (P 0x82))),(B 0x906a675e5b 15 (P 0x91888785827f7673706f6d64) (P 0xa98e8b8884827f7672706f6d6c64)),(P 0xa98e8b7e7c7675706a67666361605e),(B 0x8b6764615e5b5554 30 (B 0x8e73705d 24 (P 0xaca9a38d827c76726d) (B 0xbb918884827c7b767263 21 D (X 0 LeafCert.inExtraK0))) (P 0x8273bab8b7afa88e8a8570695d))]

theorem checkHp1_p50_0_57 : checkKAll (50) (107) 0 57 (Nat.land 0x41200040041208201 (rangeMask 0 57)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_57 = true := by rfl

def hp1Cert_p50_0_60 : List CertTree :=
[(B 0x615e5b55524f4e4c 15 (B 0x8a8876c0857f7c73706d6a5751 42 (P 0x75) (P 0x5d)) (B 0x6a 30 (B 0x8e8b8a88857f7c7673706d64 21 (P 0x696057) (P 0x908d6960)) (B 0 21 (B 0x8b877c7870646057 24 (P 0x84caa5908a817366) (P 0xae908e8a7f73635a)) (B 0xca8b8770696057 24 (P 0x908a85817c75736f) (B 0x907c737263 42 (X 0x9185766d LeafCert.inExtraK0) (P 0x84766d6c)))))),(B 0x73706a64615e5b 21 (B 0x8b857c7660 24 (B 0x906f63 42 (P 0x5d) (P 0x72)) (P 0x817f6f63)) (B 0x8b60 42 (B 0x858476756c5d 24 (P 0x87a58d88) (P 0x63)) (B 0x8576755d 24 (P 0x7263) (B 0 30 (X 0 LeafCert.inExtraK0) (X 0x8778 LeafCert.inExtraK0))))),(B 0xb4a5918a8582766c6a64615e5d5b 24 (P 0x7b6f63) (P 0x726f63)),(P 0x7675736f6c6a6664635e5d5b),(B 0x7f7673706d6a64615e5d5b55 24 (P 0x847c7b756c6663) (P 0xb8a9a099918e8a887c635a)),(B 0x7561605e514f 15 (P 0x8885827f7cc0bd73706a) (B 0x6a69 9 (B 0xc06763 30 (P 0x88827c70) (P 0x8b8a7c78)) (P 0x8a7bb8b5ac8b676463)))]

theorem checkHp1_p50_0_60 : checkKAll (50) (110) 0 60 (Nat.land 0x41200040041208201 (rangeMask 0 60)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_60 = true := by rfl

def hp1Cert_p50_0_66 : List CertTree :=
[(B 0xd0c6675d4f4c 21 (B 0x8b7c70615b5755 30 (P 0x6f6d6c6a) (P 0x6f6d6c6a60)) (B 0x6157 30 (P 0x9188857e75706c666055) (B 0x8a81787066 15 (P 0x8475736c6a695b5a51) (B 0x915b 42 (B 0x858475 24 (P 0x8d886d6c645a) (X 0x8d7b645a LeafCert.inExtraK0)) (P 0xcfb78e88858475))))),(B 0x5b54 21 (P 0xc6a59d8e8b857c73706d6a64615755) (B 0x8b6157 30 (P 0x787572706d6a6964605e55) (B 0x8e877f6d5ecfc0b1817875706a 42 (P 0x8569) (B 0x69 24 (P 0x6c) (B 0x88 9 (P 0x5a) (K 0)))))),(B 0x8b757069615b 9 (B 0xc191855e 30 (P 0x66) (P 0x736f60)) (B 0x9185635e 30 (P 0x60) (B 0x8773 24 (B 0 42 (P 0x8d7f) (P 0x6d)) (B 0 42 (P 0x6d) (P 0x827f))))),(B 0x7675645b 30 (P 0xb2aca9a6908e8a8466605e) (P 0xc6b78a84827e7c72706a66)),(B 0x8e877c6d 24 (P 0x827e) (B 0xac90887e 9 D (K 0))),(B 0x767564615b 30 (P 0x7c66605e) (B 0x8a827e72706a66 9 (P 0x847f7b6d5e) (P 0x847b6d6c635e))),(B 0xc6675d544f4c 21 (B 0x70615b5755 15 (P 0x8a7f7c6d6a6451) (P 0x828178c1beb8b5af8b51)) (B 0x6f6157 30 (P 0x9185817e75706c6055) (B 0x9187817e7870 15 (B 0x887f6dcf8e645b51 24 (B 0 42 (K 0) (P 0x5a)) (P 0x63)) (B 0xcf8e51 42 (B 0x8875726d 24 (P 0x8d6c) (P 0x5a)) (B 0xa588856d 24 (X 0x5a LeafCert.inExtraK0) (P 0x7b5a)))))),(B 0x756661605b4e4c 21 (P 0x918b847e6f) (B 0 30 (B 0xb4857f786a645e 42 (P 0x908e84) (P 0xae8884)) (B 0 15 (B 0xb4786a69 42 (P 0x908e8a8582) (B 0xa08a85 9 (P 0x635e) (P 0x7f7364))) (B 0xb4786a69 24 (P 0x8e8a877c72) (B 0x8a72 57 (B 0x90888767 9 (B 0 42 (X 0 LeafCert.inExtraK0) (P 0x6c)) (P 0x5d)) (P 0x8887))))))]

theorem checkHp1_p50_0_66 : checkKAll (50) (116) 0 66 (Nat.land 0x41200040041208201 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_0_66 = true := by rfl

def hp0Cert_p50_0 : List (List CertTree) := [hp1Cert_p50_0_9,hp1Cert_p50_0_15,hp1Cert_p50_0_21,hp1Cert_p50_0_24,hp1Cert_p50_0_30,hp1Cert_p50_0_42,hp1Cert_p50_0_57,hp1Cert_p50_0_60,hp1Cert_p50_0_66]

theorem checkHp0_p50_0 : checkHp0Cert (50) 0x41200040041208201 0 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [9,15,21,24,30,42,57,60,66] hp0Cert_p50_0 = true := by
  unfold hp0Cert_p50_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_0_66 ?_
  rfl

def hp1Cert_p50_9_15 : List CertTree :=
[]

theorem checkHp1_p50_9_15 : checkKAll (50) (74) 9 15 (Nat.land 0x41200040041208201 (rangeMask 9 15)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_15 = true := by rfl

def hp1Cert_p50_9_21 : List CertTree :=
[]

theorem checkHp1_p50_9_21 : checkKAll (50) (80) 9 21 (Nat.land 0x41200040041208201 (rangeMask 9 21)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_21 = true := by rfl

def hp1Cert_p50_9_24 : List CertTree :=
[(P 0x908e8d8a8887858275),(B 0x91908b8885827f7367 15 (X 0 LeafCert.inExtraK0) (P 0x878481787569))]

theorem checkHp1_p50_9_24 : checkKAll (50) (83) 9 24 (Nat.land 0x41200040041208201 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_24 = true := by rfl

def hp1Cert_p50_9_30 : List CertTree :=
[(B 0x888582706d6a67 21 (P 0x84afa9a69d9791908e8b78726966) (K 0xa6a391908d8a87847875726966)),(B 0x908e9c918b8582736a6967 15 (X 0x8d8a84 (LeafCert.neitherK0 [(72,[(-4,1),(2,-1)]),(66,[(-13,-1),(-7,1),(-1,-2)]),(17,[(-7,1),(-1,-1)]),(2,[(-7,1)]),(26,[(-4,-1)])])) (P 0x7e786f6c)),(B 0x88858273706d67 21 (P 0x9791908e8b848178756f6966) (P 0xa39791908e8a878478756966))]

theorem checkHp1_p50_9_30 : checkKAll (50) (89) 9 30 (Nat.land 0x41200040041208201 (rangeMask 9 30)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_30 = true := by rfl

def hp1Cert_p50_9_42 : List CertTree :=
[(B 0x856d6a67645e5d 24 (B 0x8b827673 30 (B 0 21 (X 0xc19c8e84756960 (LeafCert.neitherK0 [(72,[(-10,2),(-1,-3),(2,2),(5,3),(23,-1)]),(66,[(-13,1),(-1,-1)]),(29,[(-13,2),(-10,-1),(5,-1)]),(5,[(-13,-1)]),(32,[(-10,1)]),(50,[(2,-1)])])) (X 0xac9d8e7e7560 (LeafCert.neitherK0 [(72,[(-22,1),(-13,-1),(11,-1)]),(57,[(-22,3),(-13,-3),(-10,1),(-7,-1),(8,-1)]),(32,[(-22,-2),(-13,2),(-7,1),(17,1)]),(5,[(-22,1),(-10,2)]),(44,[(2,1)]),(29,[(-13,1),(-10,1)]),(14,[(-13,-1)])]))) (B 0x66 21 (X 0xa9a09c8e817e69 LeafCert.inExtraK0) (P 0x908e8d8887847e786f69))) (B 0x7363 30 (P 0xa09a918b8276756c66) (B 0x9a918bae827f6c 21 (P 0x84817e78726960) (P 0x75726f6960)))),(B 0x8e88878582787675736d6a6764 24 (P 0x7b6f6c) (K 0x908a7e6f6c)),(B 0x857c76736f6d6664 21 (P 0x827e7872) (K 0x8da3a29c918a847e72)),(B 0xbb8e88878582787675736d6a6764 24 (P 0x6663) (P 0x8d8a7e6f6c63))]

theorem checkHp1_p50_9_42 : checkKAll (50) (101) 9 42 (Nat.land 0x41200040041208201 (rangeMask 9 42)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_42 = true := by rfl

def hp1Cert_p50_9_57 : List CertTree :=
[(B 0x67645e5d5b585554 21 (P 0x7e7876b78b73706f6a6957) (B 0xb79a8b73706a 30 (B 0x87786966 24 (P 0xa2908d847b) (B 0x8884827c 42 (P 0x72) (P 0x6c))) (B 0xb2a0877875 24 (P 0x827c) (P 0x9691)))),(B 0x6f6c 30 (P 0xae8e8a877f7c78) (P 0x817fb2a68e8a8778)),(B 0xae8881b8b1a9a6908a847f6f6d6764635e5d 30 (P 0x7872) (K 0x72)),(P 0xa288877c7873706f6d6663),(B 0xb8b1aea6a5908a85847b6f6d696764635e5d 30 D (P 0x828172))]

theorem checkHp1_p50_9_57 : checkKAll (50) (116) 9 57 (Nat.land 0x41200040041208201 (rangeMask 9 57)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_57 = true := by rfl

def hp1Cert_p50_9_60 : List CertTree :=
[(B 0x6d6a6764 24 (P 0x8e8b8885827f767370) (B 0x736c 30 (P 0x8b8a87827f7670) (P 0x918a7f72))),(B 0xc1b1ae8e8b7f706a6766645e5b585755 30 (P 0x84787560) (B 0x8884787260 24 (P 0x6f5a) (B 0x5a 42 (K 0x6c5d) (K 0x6c5d)))),(B 0xc1a08e7f706d67645e5b5a58575552 30 (P 0x6fc7b88a88878278767372) (P 0xb1a39c918d8a827b6954)),(P 0x918887817f7e7b767372706f6d6c6a676463605e5a585755),(B 0x7f7673706f6d6a6764635e 30 (P 0x7b726960) (K 0x908d817e7b6960)),(B 0x67645e5b58555248 15 (B 0x6d6a 21 (P 0xafa6a3a09d9a9791908e8b8885827f737057) (B 0x70574b 30 (P 0xafa9a39d9791908e8b8a8885827f73) (P 0xafa6a3a2908b87cac78a7f7869))) (B 0x6d6a635145 21 (P 0x82b1ae8e8b7f7069) (P 0x8a817eb8b5b28e7f7069)))]

theorem checkHp1_p50_9_60 : checkKAll (50) (119) 9 60 (Nat.land 0x41200040041208201 (rangeMask 9 60)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_60 = true := by rfl

def hp1Cert_p50_9_66 : List CertTree :=
[(B 0x66645e5b 21 (P 0x8d87847e7b726f6a6960) (B 0x70 42 (B 0xbbbaa58b857e75 24 (P 0x847b6d) (P 0x847b6d)) (B 0 57 (B 0x8882b1ae8e817f6a675d 24 (P 0x63) (P 0x6c)) (P 0xba9d8e817b6c675d)))),(P 0x817e7b786f6c),(B 0x8a7c6766 42 (P 0xb7ac9085817b76756c) (B 0x817f726d6c 15 (P 0x847e6f64) (B 0x7e64 30 (P 0x827369) (K 0x7369)))),(B 0x6d6a 15 (P 0x6f) (P 0xa2969188877370)),(P 0x7e7b7875),(B 0x6766 21 (B 0x6c6160 15 (P 0x847e706f69) (P 0x84817e786f69)) (B 0 30 (B 0x6a5e 24 (B 0x7c 15 (P 0x88877f78736f6d) (P 0x91877873726d69)) (P 0xb7aea2918d8a7f7c)) (B 0x78 15 (B 0x8e73bbba8a87706f 24 (P 0x8885725e) (P 0x726463)) (B 0xc6a09691908a876a69 42 (P 0x75) (B 0x7f 24 (K 0x6d63) (K 0x6d63)))))),(B 0x66645e5b 21 (B 0x6f 42 (B 0x8b847e75 24 D (P 0x918d857b766d)) (P 0x828173bdbab7b4a98b85)) (P 0x8d8a7bb8847e78706f6a6960))]

theorem checkHp1_p50_9_66 : checkKAll (50) (125) 9 66 (Nat.land 0x41200040041208201 (rangeMask 9 66)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_9_66 = true := by rfl

def hp0Cert_p50_9 : List (List CertTree) := [hp1Cert_p50_9_15,hp1Cert_p50_9_21,hp1Cert_p50_9_24,hp1Cert_p50_9_30,hp1Cert_p50_9_42,hp1Cert_p50_9_57,hp1Cert_p50_9_60,hp1Cert_p50_9_66]

theorem checkHp0_p50_9 : checkHp0Cert (50) 0x41200040041208201 9 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [15,21,24,30,42,57,60,66] hp0Cert_p50_9 = true := by
  unfold hp0Cert_p50_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_9_66 ?_
  rfl

def hp1Cert_p50_15_21 : List CertTree :=
[]

theorem checkHp1_p50_15_21 : checkKAll (50) (86) 15 21 (Nat.land 0x41200040041208201 (rangeMask 15 21)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_15_21 = true := by rfl

def hp1Cert_p50_15_24 : List CertTree :=
[(X 0xa09791908e8b88827f7b756d6c6a (LeafCert.neither [26] [(81,[(-16,-1),(-10,2),(-7,-2)]),(66,[(-7,1),(-1,-1)]),(57,[(5,1),(8,-1)]),(29,[(5,1)]),(14,[(-7,1)]),(2,[(-10,-1)]),(35,[(14,1)])] [81] [[(2,-1),(5,1),(14,1),(26,-1),(29,3),(32,1),(35,-1),(54,-1),(57,2),(66,2),(72,-1),(81,2),(87,-1)]] 0 1 [(-16,-2),(-10,1),(5,1),(8,-3),(14,2)]))]

theorem checkHp1_p50_15_24 : checkKAll (50) (89) 15 24 (Nat.land 0x41200040041208201 (rangeMask 15 24)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_15_24 = true := by rfl

def hp1Cert_p50_15_30 : List CertTree :=
[(K 0x8d8a88878482817f),(P 0x8b8a88878482817f)]

theorem checkHp1_p50_15_30 : checkKAll (50) (95) 15 30 (Nat.land 0x41200040041208201 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_15_30 = true := by rfl

def hp1Cert_p50_15_42 : List CertTree :=
[(B 0x8e8b8885827f7673706d6a64 30 (B 0x7566 24 (P 0x847b) (P 0x817b)) (P 0x9190877e7875)),(B 0x8b857f6f6a645b 30 (P 0x908d8a8887848278767573706d6966605d) (K 0x918e8d8a88878482817e78757369605d)),(P 0xa3918e8d8a888584827f7e7b76757372706f6d6c66646360)]

theorem checkHp1_p50_15_42 : checkKAll (50) (107) 15 42 (Nat.land 0x41200040041208201 (rangeMask 15 42)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_15_42 = true := by rfl

def hp1Cert_p50_15_57 : List CertTree :=
[(B 0x706a645e5b57514c 24 (P 0xaca6a39d9a9791908e8b88827f76736d674e) (P 0xafa6a0918e8a888782b7b19f9990766c67635d4e)),(B 0xc7908b7f736a6766645e5b5551 30 (P 0xbba997918a88878278766d) (B 0x8e78 42 (P 0x75726f6d6c6960) (K 0xa0918d88766d6c6960))),(P 0x7f7e7b78767573706f6d6c69676463),(P 0x7f7e7b78767573706f6d6c6a69676463)]

theorem checkHp1_p50_15_57 : checkKAll (50) (122) 15 57 (Nat.land 0x41200040041208201 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_15_57 = true := by rfl

def hp1Cert_p50_15_60 : List CertTree :=
[(B 0x6f6a6461 42 (B 0xb48bb8847e75 24 (P 0x7372) (P 0x87857b76726d)) (B 0x8b85 24 (B 0x88847f7b76706d6c63 30 D (P 0x72)) (B 0x8881767372706d6c63 30 (K 0x7869) (K 0x7869)))),(B 0x8b706f 42 (B 0x7cb7847f78b2a39f8d7b75 30 D (X 0 LeafCert.inExtraK0)) (B 0x8dac8884817b76726d6c 30 (P 0x73) (K 0))),(B 0x878172706f6d 42 (P 0x7b76756c) (X 0x9184826c (LeafCert.inExtraNotLoss 0x1000004040008100020000000 1 [(-16,-1),(6,-1)]))),(P 0x888582817f7b78757372706f6d),(B 0x5e 42 (B 0x8b75706d6a6764 21 (B 0x7e73 24 D (P 0x8d857b72)) (P 0x7e766f)) (B 0 21 (B 0xb58b858273706d6a676461 24 (P 0x8a887f6c) (B 0x88876c63 30 (P 0x847f69) (P 0x848169))) (B 0x8b85706f60 24 (P 0x816dc0a5908e888476726c6763) (P 0xb7b191908d8884766c676463))))]

theorem checkHp1_p50_15_60 : checkKAll (50) (125) 15 60 (Nat.land 0x41200040041208201 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_15_60 = true := by rfl

def hp1Cert_p50_15_66 : List CertTree :=
[(B 0x66645e5b 42 (P 0x8a88b4b1a58b85826f6d6a) (B 0xbab79c8b85786f 30 (P 0x7573727069) (P 0x817e69))),(B 0x665e 21 (P 0xc1a0918e887f7673706f6d6a67645b) (B 0x57 30 (P 0x7e787673706d6c6a6764605b) (B 0xcac1918e7c73706a5b 42 (P 0x7e7b76726d6c696764) (P 0x847f7b76726d6c696764)))),(B 0x665e5b 21 (B 0x90aca585827c73706a6457 42 (P 0xbb8e8a75) (P 0xcac48e817569)) (B 0x786a57 24 (P 0x978e88877fc0b7827c7370635a) (B 0xb7b49c91907c73635a 42 (P 0x7b6764605d) (K 0x8e87817e696460)))),(B 0xb4a38b827f756d6a6766 21 (P 0x6f) (P 0x847e73)),(B 0x66 21 (P 0xc1a0918e887f7673706f6d6a67645e5b) (B 0x9057 30 (P 0x847f7b787673706d6c6a6764605e5b) (B 0x73706a5b 42 (K 0x918e8d84817f7e7b76756c645e) (P 0xc1b297918e847f7b766d6c696764)))),(B 0xbb6f6a665d5b 42 (B 0xb4a58b7e6d 30 (P 0x817873) (P 0x817b78)) (P 0x887f7673b4a38b85847e))]

theorem checkHp1_p50_15_66 : checkKAll (50) (131) 15 66 (Nat.land 0x41200040041208201 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (50))))) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) hp1Cert_p50_15_66 = true := by rfl

def hp0Cert_p50_15 : List (List CertTree) := [hp1Cert_p50_15_21,hp1Cert_p50_15_24,hp1Cert_p50_15_30,hp1Cert_p50_15_42,hp1Cert_p50_15_57,hp1Cert_p50_15_60,hp1Cert_p50_15_66]

theorem checkHp0_p50_15 : checkHp0Cert (50) 0x41200040041208201 15 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [21,24,30,42,57,60,66] hp0Cert_p50_15 = true := by
  unfold hp0Cert_p50_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_15_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_15_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_15_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p50_15_66 ?_
  rfl

def hp0Cert_p50_21 : List (List CertTree) :=
[[],[(X 0x978e8584827f75736f (LeafCert.inExtraNotLoss 0 3 [(-1,4),(2,-7),(5,-4),(14,4),(17,-8),(23,1),(24,-7)]))],[(B 0x888584827f7673706f6d 30 (X 0x877572 LeafCert.inExtraK0) (P 0x8e8d877b7872)),(P 0xac9d979691908a8885827f7e7b767573726f6c6a)],[(B 0x7f7673706a676463615e575251 30 (P 0x908d8a8885827c786c6954) (B 0xb28e8778 42 (X 0x8582816f6c69605d5a LeafCert.inExtraK0) (P 0x8d8a7e7b6f6c69605d5a))),(B 0x88827f7c7b787673726c6a 42 (P 0x7e75) D),(P 0x8d888584827f7e7b7876757372706c6a696763615e5d)],[(B 0x7f76706a676463615b5a5755 30 (P 0x8785827c75736f605d54) (P 0xa28d8a88817372c7c48e877875)),(B 0x8eaeac857c73706d6a6461 24 (B 0x9088877f6f63 42 (P 0x75) (P 0x7e)) (B 0x8a6f 42 (P 0x75726c) (K 0x9088877572))),(B 0xa69d8e8b857f7875706a6461 24 (P 0x8d8a82817b736f6c) (K 0x908a8281736f6c60)),(B 0x76706a676463615d5b51 30 (P 0x8785827f7c75737260) (B 0x8e87817f787260 42 (P 0x827b756f) (P 0x8a827b6f6c69)))],[(B 0x6d6a6664615e 60 (P 0xb48a87847b78726f5d) (B 0x70 42 (B 0xbb8482756f 30 (P 0x919087857e) (P 0x817f7e78)) (P 0x8d84a38a8582786f))),(P 0x857f7c7b767372706d6a66646361),(P 0xa59f9a8d8b84827e78706f6d6c),(P 0x8e857b78767372706d6a6966646361),(B 0xb49f8776 57 (P 0x887f7b73) (B 0xb1a591 42 (P 0x847e) (P 0x887e)))]]

theorem checkHp0_p50_21 : checkHp0Cert (50) 0x41200040041208201 21 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [24,30,42,57,60,66] hp0Cert_p50_21 = true := by rfl

def hp0Cert_p50_24 : List (List CertTree) :=
[[],[(X 0x909c918d8a8785847e7c7b7876666463 LeafCert.inExtraK0)],[(B 0x7c78736d676463 42 (P 0x8e8a87857e766f69) (P 0x91908e8d887b7675726f6c69)),(X 0xb88d82b2a991908a847c7675736f6d69676463605e (LeafCert.inExtraNotLoss 0x4000800020000040008000200000 1 []))],[(B 0x827f7c7b7673706f6d6a69676463 42 (X 0x8a887e6c (LeafCert.neither [29] [(81,[(-7,-1)])] [81] [[(29,1),(35,1),(47,-1),(57,-1),(59,1),(65,-1),(71,1),(77,-1),(81,2),(87,-1),(105,1)]] 0 1 [(-7,-1)])) (P 0x8e8a887e726c)),(B 0x7f73b7ae8b70676463 30 (P 0xa39791908e8a8885827c69) (P 0x8d8a87827c7b786960))],[(P 0x87827f7c787673706d6a),(B 0x85817f7b756d6c676663 30 (P 0xa28aaca690847c706a) (P 0x8a88847e7c7876706a64)),(B 0x665a57 30 (P 0xbbaca09182817c766f6d6a6764) (B 0x917c78736a69 42 (X 0xb7a99c8e8a85847e75726764 LeafCert.inExtraK0) (X 0xa9a58e8d8884726c67645e (LeafCert.neither [44,77] [(30,[(-22,-1)])] [44,77] [[(30,1),(35,-1),(39,-1),(44,1),(54,1),(59,-1),(81,-1),(86,1),(87,1),(92,-1),(105,-1),(110,1)],[(30,-1),(35,1),(39,1),(59,1),(77,1),(81,1),(92,1),(96,1),(105,1),(110,-1)]] 0x100c020000040100000000000 1 [])))),(P 0x87847e7c786f6d6a)]]

theorem checkHp0_p50_24 : checkHp0Cert (50) 0x41200040041208201 24 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [30,42,57,60,66] hp0Cert_p50_24 = true := by rfl

def hp0Cert_p50_30 : List (List CertTree) :=
[[],[(P 0xa2918e8d8b887f7e7c7b787673726f)],[(P 0x8e8b8a87858482817e7c78757372706f6c6a696460),(P 0x908e8887857f7c78767372706f6d6c6a696763605d5a57)],[(P 0x908e8b8a84827f7e7c7876757372706d696663),(P 0xa0918e8a88877c7b7873),(B 0x7c706d6a66645e 42 (B 0xbbaca59a8b8275 57 (P 0x5d) (X 0x736c63 LeafCert.inExtraK0)) (P 0x72bb8d888785b1aeac908b827f7e60))]]

theorem checkHp0_p50_30 : checkHp0Cert (50) 0x41200040041208201 30 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [42,57,60,66] hp0Cert_p50_30 = true := by rfl

def hp0Cert_p50_42 : List (List CertTree) :=
[[],[(P 0x8b8a887270)],[(P 0x908e88878584817e787675726d6c6a69),(B 0x8a857c78767572 57 (X 0x87 LeafCert.inExtraK0) (P 0x8887))]]

theorem checkHp0_p50_42 : checkHp0Cert (50) 0x41200040041208201 42 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [57,60,66] hp0Cert_p50_42 = true := by rfl

def hp0Cert_p50_57 : List (List CertTree) :=
[[],[(P 0x8a88)]]

theorem checkHp0_p50_57 : checkHp0Cert (50) 0x41200040041208201 57 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [60,66] hp0Cert_p50_57 = true := by rfl

def hp0Cert_p50_60 : List (List CertTree) :=
[[]]

theorem checkHp0_p50_60 : checkHp0Cert (50) 0x41200040041208201 60 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [66] hp0Cert_p50_60 = true := by rfl

def hp0Cert_p50_66 : List (List CertTree) :=
[]

theorem checkHp0_p50_66 : checkHp0Cert (50) 0x41200040041208201 66 (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) [] hp0Cert_p50_66 = true := by rfl

def treeCert_p50 : List (List (List CertTree)) := [hp0Cert_p50_0,hp0Cert_p50_9,hp0Cert_p50_15,hp0Cert_p50_21,hp0Cert_p50_24,hp0Cert_p50_30,hp0Cert_p50_42,hp0Cert_p50_57,hp0Cert_p50_60,hp0Cert_p50_66]

theorem checkTree_p50 : checkForSCert (50) (inExtraK0 (50)) (inExtra (50)) (inLoss (50)) treeCert_p50 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(50 : Int))) = 0x41200040041208201 := by rfl
  have hA : (Nat.land 0x41200040041208201 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x41200040041208201 = [0,9,15,21,24,30,42,57,60,66] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p50
  refine checkForSCertLoop_cons checkHp0_p50_0 ?_
  refine checkForSCertLoop_cons checkHp0_p50_9 ?_
  refine checkForSCertLoop_cons checkHp0_p50_15 ?_
  refine checkForSCertLoop_cons checkHp0_p50_21 ?_
  refine checkForSCertLoop_cons checkHp0_p50_24 ?_
  refine checkForSCertLoop_cons checkHp0_p50_30 ?_
  refine checkForSCertLoop_cons checkHp0_p50_42 ?_
  refine checkForSCertLoop_cons checkHp0_p50_57 ?_
  refine checkForSCertLoop_cons checkHp0_p50_60 ?_
  refine checkForSCertLoop_cons checkHp0_p50_66 ?_
  rfl

def hp1Cert_p51_0_14 : List CertTree :=
[]

theorem checkHp1_p51_0_14 : checkKAll (51) (65) 0 14 (Nat.land 0x6084010086420c001 (rangeMask 0 14)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_14 = true := by rfl

def hp1Cert_p51_0_26 : List CertTree :=
[(P 0x787271),(P 0x8785)]

theorem checkHp1_p51_0_26 : checkKAll (51) (77) 0 26 (Nat.land 0x6084010086420c001 (rangeMask 0 26)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 26)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 26)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_26 = true := by rfl

def hp1Cert_p51_0_29 : List CertTree :=
[(K 0x88848380),(P 0x8d88848380),(P 0x8e83807f70)]

theorem checkHp1_p51_0_29 : checkKAll (51) (80) 0 29 (Nat.land 0x6084010086420c001 (rangeMask 0 29)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_29 = true := by rfl

def hp1Cert_p51_0_35 : List CertTree :=
[(P 0x7f7d787674),(B 0xa891867c767574716d6b6765 21 D (B 0x9082 14 D (B 0 15 (P 0x7a) (X 0 LeafCert.inExtraK0)))),(B 0x83716b676562 26 (B 0x7c76b2918d877e7d746d 21 D (B 0x82 14 D (B 0 15 (P 0x7a) (X 0 LeafCert.inExtraK0)))) (P 0x91877d7c7674706d64)),(P 0x7573)]

theorem checkHp1_p51_0_35 : checkKAll (51) (86) 0 35 (Nat.land 0x6084010086420c001 (rangeMask 0 35)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_35 = true := by rfl

def hp1Cert_p51_0_44 : List CertTree :=
[(P 0x8988857d7a787673),(B 0x8c7a7673716b 14 (P 0x80) (P 0x897f78)),(P 0x7271),(P 0x8685847d76757473),(B 0x8c837a7673716b 14 (P 0x887d) (B 0x7f78 26 (P 0x74) (B 0x7c 21 D (K 0)))),(P 0x7e7d7a787673),(B 0x766765 26 (B 0x85b2a984756d 21 (P 0x807f) (B 0x9186 15 (P 0x8c) (B 0 14 (P 0x8988) (B 0 30 D (B 0 29 (X 0x71 LeafCert.inExtraK0) (X 0x71 LeafCert.inExtraK0)))))) (P 0x86857e7d7c746d))]

theorem checkHp1_p51_0_44 : checkKAll (51) (95) 0 44 (Nat.land 0x6084010086420c001 (rangeMask 0 44)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 44)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 44)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_44 = true := by rfl

def hp1Cert_p51_0_54 : List CertTree :=
[]

theorem checkHp1_p51_0_54 : checkKAll (51) (105) 0 54 (Nat.land 0x6084010086420c001 (rangeMask 0 54)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_54 = true := by rfl

def hp1Cert_p51_0_59 : List CertTree :=
[(P 0x80787773706d),(B 0x776b65625f5e5c 21 (P 0x7a767472717061) (B 0xb88f807061 26 (P 0x908676) (B 0x9176 29 D (P 0x88)))),(P 0xbcbab88177727165625f5e5c),(P 0x8cb68f8d80777065625f5e5c),(B 0x776b65625f5e5c 21 (P 0x7f7d7a7674727161) (B 0xa98f807061 35 (P 0xb1918c) (P 0xaf8e74))),(P 0x8077706f6d6b66656462)]

theorem checkHp1_p51_0_59 : checkKAll (51) (110) 0 59 (Nat.land 0x6084010086420c001 (rangeMask 0 59)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 59)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_59 = true := by rfl

def hp1Cert_p51_0_65 : List CertTree :=
[(B 0x896e655f5c5b5655 26 (P 0x7d76756f67) (B 0x8d 29 (P 0x7f7673716760) (B 0 21 (P 0xa090807e7a716462) (B 0xbeaf84 44 (P 0x6b6a) (B 0x7162 35 (B 0x88 30 (P 0x8f8073) (P 0x7873)) (B 0x7f 30 (P 0x7873) (P 0x8280736b))))))),(P 0x8c86817d7a7471706e6b6564625f5c5b),(B 0x847e7d756f6e 29 (P 0x8e8b6a) (P 0x8e8b716a)),(B 0xab908e87817c786e 21 D (B 0 30 D (B 0 35 D (K 0)))),(P 0x7a7471706e6d6b6564625f5c5b),(P 0x7a75716f6361605f5b),(B 0x7767625f5c4f4d4c 15 (P 0x767370c1c085806e) (P 0x8ebb898685806e6564))]

theorem checkHp1_p51_0_65 : checkKAll (51) (116) 0 65 (Nat.land 0x6084010086420c001 (rangeMask 0 65)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 65)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 65)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_65 = true := by rfl

def hp1Cert_p51_0_66 : List CertTree :=
[(B 0x896d6564635f5e5c5b 44 D (B 0x8162 21 D (B 0 30 D (B 0 35 D (B 0 26 (P 0x6f66) (B 0x66 29 (K 0x7169) (K 0x7169))))))),(B 0x7d6d 30 D (B 0x70 35 (B 0x916b 29 (X 0x69 LeafCert.inExtraK0) (X 0x69 LeafCert.inExtraK0)) (P 0x6f6b))),(B 0x9072716d 35 (P 0x6f6b) (B 0x6b 30 D (K 0))),(P 0x6f6d),(B 0x86816d6564 30 D (B 0 29 (B 0x7169 26 (B 0x66 35 (X 0x85 LeafCert.inExtraK0) (P 0x6f6b)) (B 0x66 35 (P 0x6f) (K 0x6b))) (B 0x7169 26 (B 0x66 35 (X 0x85 LeafCert.inExtraK0) (P 0x6f6b)) (B 0x66 35 (P 0x6f) (K 0x6b))))),(B 0x706d69666564625f5e 14 (P 0x8063) (P 0x8763)),(B 0x6e6564635f5e5b5a575655545150 44 (P 0x81696662) (B 0x81 59 (P 0x877769665c53) (B 0x5c 21 (P 0x6a6966) (B 0 30 (P 0x8db37d7a73) (B 0 35 (P 0x6b) (B 0x8f 26 (P 0x6f66) (B 0x7066 54 (P 0x58) (B 0 29 (K 0x7169) (K 0x7169)))))))))]

theorem checkHp1_p51_0_66 : checkKAll (51) (117) 0 66 (Nat.land 0x6084010086420c001 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (51))))) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) hp1Cert_p51_0_66 = true := by rfl

def hp0Cert_p51_0 : List (List CertTree) := [hp1Cert_p51_0_14,hp1Cert_p51_0_26,hp1Cert_p51_0_29,hp1Cert_p51_0_35,hp1Cert_p51_0_44,hp1Cert_p51_0_54,hp1Cert_p51_0_59,hp1Cert_p51_0_65,hp1Cert_p51_0_66]

theorem checkHp0_p51_0 : checkHp0Cert (51) 0x6084010086420c001 0 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [14,15,21,26,29,30,35,44,54,59,65,66] hp0Cert_p51_0 = true := by
  unfold hp0Cert_p51_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_14 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_29 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p51_0_66 ?_
  rfl

def hp0Cert_p51_14 : List (List CertTree) :=
[[],[(P 0x908f8e8d8c8b8985846b)],[],[],[(P 0x89),(P 0x8e868481)],[(B 0x85848076 26 (P 0x7c) (B 0x7d 30 D (B 0x87 29 D (B 0 21 (P 0x7a) (X 0x8281 (LeafCert.inLossNotExtra [29] [(50,[(16,-1)])] [50] [[(29,1),(30,1),(50,2),(51,1),(71,1)]]))))))],[(B 0x8c8472706e6d 21 (P 0x86817771) (B 0x87818071 26 (P 0x76) (B 0x92 29 D (B 0 30 D (B 0 35 (X 0x73 (LeafCert.inLossNotExtra [29] [(50,[(6,1)])] [50] [[(29,1),(30,1),(50,2),(51,1),(59,1),(71,1),(80,1)]])) (K 0x7f73))))))],[(P 0x746547)],[(B 0x84726e6d696564635f5e 21 (P 0x81777362) (B 0x7771 29 (P 0x8773) (B 0x9e8f 44 D (B 0x6a 30 D (B 0x8e 26 (P 0x67) (B 0 54 (P 0x60) (B 0 35 (X 0x73 (LeafCert.inLossNotExtra [29] [(50,[(-9,1)])] [50] [[(29,1),(30,1),(50,2),(51,1),(71,1),(74,1),(95,1)]])) (K 0x7370))))))))],[]]

theorem checkHp0_p51_14 : checkHp0Cert (51) 0x6084010086420c001 14 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [15,21,26,29,30,35,44,54,59,65,66] hp0Cert_p51_14 = true := by rfl

def hp0Cert_p51_15 : List (List CertTree) :=
[[],[],[(P 0x86858382),(P 0x8c8a898583827f7d7c7b747371)],[(P 0x8b8a89)],[(B 0x8fa39d8c89807271706e6b6967 26 (P 0x7f7d) (P 0x867d)),(P 0x8a897f7e7d7666),(B 0x8fa39d8c8983807271706e6b6967 26 (P 0x7d) (K 0x8b)),(P 0x7573)],[(B 0xb184817a77716e6b655f5e 26 (B 0xa59f8b857f7c5d 29 (B 0 30 (P 0x82) (P 0x8d)) (P 0x90)) (P 0x8b86857f7c75706d)),(P 0x89868580),(P 0x8583),(P 0x8583),(B 0x8c80716e6b67625f5e 26 (P 0x7675665d) (B 0x91867f7e7d7c6f6d6664 29 D (B 0 30 D (K 0x7a))))],[(P 0x86807c7a76),(P 0x87807c7a76)],[(B 0x81776e6d6b656462 26 (P 0x807c7a7675) (B 0x8b70 29 (P 0x7f7a787471) (B 0x90 35 (P 0x827a) (B 0x857f 44 (P 0xa58886) (P 0x8e88))))),(P 0x86857e7c7a777571),(B 0x928f817a787773716e6d 30 D (B 0 44 D (B 0 35 (K 0x7470) (K 0x7470)))),(P 0x82807a787771706e6d6b),(B 0x8c89887e7a777371 30 D (K 0)),(P 0x82807a787771706e6d6b),(P 0x8c8a846f6e6d666564)],[(B 0x85beb4847765645f5c5b 30 (P 0x867d7a74736e) (B 0x7a 29 (P 0x72706d6b) (B 0x8fba8e 35 (P 0x70) (P 0x898873)))),(B 0x756f6766645f 30 (P 0x898071baaf8d7e7b6e5c) (P 0x9c928d8a7e6e5c)),(B 0x6964605f 26 (P 0x66) (B 0x8274c0b290817c78726e6d67 21 D (P 0x71))),(B 0xc1695f5c 26 (P 0x7e7a7574726e67) (B 0x8d8a7e75 35 (B 0xa3a08f8c89877f7d7861 21 D (B 0 44 (P 0x74) (X 0 LeafCert.inExtraK0))) (P 0x87857f7d70))),(P 0x7d78),(P 0x91908e8783806f6e6b63625f),(P 0x8976756f6b635f),(B 0xb4776b675e5c5b 29 (P 0x7c72706e6d) (B 0x8f 35 (P 0x89827473706e) (B 0x89 30 (P 0x8b85807d7a73) (P 0xa39185736e))))]]

theorem checkHp0_p51_15 : checkHp0Cert (51) 0x6084010086420c001 15 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [21,26,29,30,35,44,54,59,65,66] hp0Cert_p51_15 = true := by rfl

def hp0Cert_p51_21 : List (List CertTree) :=
[]

theorem checkHp0_p51_21 : checkHp0Cert (51) 0x6084010086420c001 21 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [26,29,30,35,44,54,59,65,66] hp0Cert_p51_21 = true := by rfl

def hp0Cert_p51_26 : List (List CertTree) :=
[]

theorem checkHp0_p51_26 : checkHp0Cert (51) 0x6084010086420c001 26 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [29,30,35,44,54,59,65,66] hp0Cert_p51_26 = true := by rfl

def hp0Cert_p51_29 : List (List CertTree) :=
[]

theorem checkHp0_p51_29 : checkHp0Cert (51) 0x6084010086420c001 29 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [30,35,44,54,59,65,66] hp0Cert_p51_29 = true := by rfl

def hp0Cert_p51_30 : List (List CertTree) :=
[]

theorem checkHp0_p51_30 : checkHp0Cert (51) 0x6084010086420c001 30 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [35,44,54,59,65,66] hp0Cert_p51_30 = true := by rfl

def hp0Cert_p51_35 : List (List CertTree) :=
[]

theorem checkHp0_p51_35 : checkHp0Cert (51) 0x6084010086420c001 35 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [44,54,59,65,66] hp0Cert_p51_35 = true := by rfl

def hp0Cert_p51_44 : List (List CertTree) :=
[]

theorem checkHp0_p51_44 : checkHp0Cert (51) 0x6084010086420c001 44 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [54,59,65,66] hp0Cert_p51_44 = true := by rfl

def hp0Cert_p51_54 : List (List CertTree) :=
[]

theorem checkHp0_p51_54 : checkHp0Cert (51) 0x6084010086420c001 54 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [59,65,66] hp0Cert_p51_54 = true := by rfl

def hp0Cert_p51_59 : List (List CertTree) :=
[]

theorem checkHp0_p51_59 : checkHp0Cert (51) 0x6084010086420c001 59 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [65,66] hp0Cert_p51_59 = true := by rfl

def hp0Cert_p51_65 : List (List CertTree) :=
[]

theorem checkHp0_p51_65 : checkHp0Cert (51) 0x6084010086420c001 65 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [66] hp0Cert_p51_65 = true := by rfl

def hp0Cert_p51_66 : List (List CertTree) :=
[]

theorem checkHp0_p51_66 : checkHp0Cert (51) 0x6084010086420c001 66 (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) [] hp0Cert_p51_66 = true := by rfl

def treeCert_p51 : List (List (List CertTree)) := [hp0Cert_p51_0,hp0Cert_p51_14,hp0Cert_p51_15,hp0Cert_p51_21,hp0Cert_p51_26,hp0Cert_p51_29,hp0Cert_p51_30,hp0Cert_p51_35,hp0Cert_p51_44,hp0Cert_p51_54,hp0Cert_p51_59,hp0Cert_p51_65,hp0Cert_p51_66]

theorem checkTree_p51 : checkForSCert (51) (inExtraK0 (51)) (inExtra (51)) (inLoss (51)) treeCert_p51 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(51 : Int))) = 0x6084010086420c001 := by rfl
  have hA : (Nat.land 0x6084010086420c001 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x6084010086420c001 = [0,14,15,21,26,29,30,35,44,54,59,65,66] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p51
  refine checkForSCertLoop_cons checkHp0_p51_0 ?_
  refine checkForSCertLoop_cons checkHp0_p51_14 ?_
  refine checkForSCertLoop_cons checkHp0_p51_15 ?_
  refine checkForSCertLoop_cons checkHp0_p51_21 ?_
  refine checkForSCertLoop_cons checkHp0_p51_26 ?_
  refine checkForSCertLoop_cons checkHp0_p51_29 ?_
  refine checkForSCertLoop_cons checkHp0_p51_30 ?_
  refine checkForSCertLoop_cons checkHp0_p51_35 ?_
  refine checkForSCertLoop_cons checkHp0_p51_44 ?_
  refine checkForSCertLoop_cons checkHp0_p51_54 ?_
  refine checkForSCertLoop_cons checkHp0_p51_59 ?_
  refine checkForSCertLoop_cons checkHp0_p51_65 ?_
  refine checkForSCertLoop_cons checkHp0_p51_66 ?_
  rfl

def hp0Cert_p53_21 : List (List CertTree) :=
[[],[(P 0x908d8b8a888785827e7c7b75737270)],[(K 0xb5a9a6a39391908d8b888785827c7b767573706d69676360),(P 0xa9a6a39f918d8b8a8785827c7b78767573706f6d696360)],[(B 0x9391908d8b8885827f7c76736d6a676664615554 39 (P 0xb587817e7b7560) (P 0x81756c60)),(B 0x9184c4b28a87827c7876736d6a69676661 39 (P 0x5d) (K 0x817b726f6c60))],[(B 0x8b7c76736d6a6766645e5a58 42 (B 0xca877b69 39 (P 0x8884828175726360) (X 0x888584726f6360 (LeafCert.inExtraNotLoss 0x8101020048900000000000 1 []))) (B 0xb29187827b5d 39 (K 0x8d8884816c6360) (K 0x8d8481726c60))),(B 0x7c78736d69675e 24 (P 0xaca6a3a29f91908d8b8a87767566) (B 0x90b1ac8b8a63 39 (P 0x8d888781756f60) (X 0x81b58887856f60 (LeafCert.neither [44,65] [(14,[(-13,-1)])] [44,65] [[(14,1),(29,-1),(35,1),(44,1),(51,1),(66,-1),(72,1),(80,1),(81,1),(117,1)],[(14,-1),(29,1),(35,-1),(65,1),(66,1),(81,-1),(87,1),(117,-1)]] 0x8101020008100000000000 1 [])))),(B 0xc47c76736d6a676664605e54 42 (P 0xa59391908b8a877569) D)],[(B 0x73706d6a69675b5a 54 (P 0x8e8d8b88827f7c) (B 0x8e7c72 39 (P 0x8a847f75) (P 0x8d8a7f75))),(P 0x8e88847f7c767573706d),(P 0x8d8785827f7c7b78767372706f6c),(B 0x938e88827f7c7673706d6a6967 39 (P 0x6c) (P 0xac84)),(B 0x917c76736d6a696764 42 (P 0x908e8a88858278) D)]]

theorem checkHp0_p53_21 : checkHp0Cert (53) 0x40240048001200000 21 (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) [24,39,42,54,57,66] hp0Cert_p53_21 = true := by rfl

def hp0Cert_p53_24 : List (List CertTree) :=
[[],[(P 0x8d8b8a8887858482817f7c7b76756357)],[(B 0xa69c939084b2ab918e8a8887827f7b78706a6966646361 39 (P 0x6c60) (K 0x60))],[(P 0x93908d888584827f7c7b76757372706c676663),(K 0x8a888584827f7e7c7b76757372706c6a676663),(P 0x8b8a817e7bbbb8b5b2a091827f73706a676663)],[(P 0x817c76),(P 0x8582817f7c7b78767572706f6d6a6966),(B 0x7672706a67665e 42 (P 0x9391908a8882786f6963) (P 0xa39c8e8a88877c7b786f6963)),(B 0x88857f7c7673706d6a675e5b 42 (B 0x7869 39 (P 0x60) (P 0x84816c)) (P 0x8da09c99916963))]]

theorem checkHp0_p53_24 : checkHp0Cert (53) 0x40240048001200000 24 (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) [39,42,54,57,66] hp0Cert_p53_24 = true := by rfl

def hp0Cert_p53_39 : List (List CertTree) :=
[[],[(P 0x908e8d8a7b787675726f6c676664)],[(P 0x8d8b8a8887858482817f7e7b78767573726c6a6463)],[(B 0x858482817f7e78757270 54 (P 0x8e8b) (P 0xa08e8b))]]

theorem checkHp0_p53_39 : checkHp0Cert (53) 0x40240048001200000 39 (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) [42,54,57,66] hp0Cert_p53_39 = true := by rfl

def hp0Cert_p53_42 : List (List CertTree) :=
[[],[(P 0x8e8d8b7573)],[(P 0x8e8b8a8882)]]

theorem checkHp0_p53_42 : checkHp0Cert (53) 0x40240048001200000 42 (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) [54,57,66] hp0Cert_p53_42 = true := by rfl

def hp0Cert_p53_54 : List (List CertTree) :=
[]

theorem checkHp0_p53_54 : checkHp0Cert (53) 0x40240048001200000 54 (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) [57,66] hp0Cert_p53_54 = true := by rfl

def hp0Cert_p53_57 : List (List CertTree) :=
[]

theorem checkHp0_p53_57 : checkHp0Cert (53) 0x40240048001200000 57 (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) [66] hp0Cert_p53_57 = true := by rfl

def hp0Cert_p53_66 : List (List CertTree) :=
[]

theorem checkHp0_p53_66 : checkHp0Cert (53) 0x40240048001200000 66 (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) [] hp0Cert_p53_66 = true := by rfl

def treeCert_p53 : List (List (List CertTree)) := [hp0Cert_p53_21,hp0Cert_p53_24,hp0Cert_p53_39,hp0Cert_p53_42,hp0Cert_p53_54,hp0Cert_p53_57,hp0Cert_p53_66]

theorem checkTree_p53 : checkForSCert (53) (inExtraK0 (53)) (inExtra (53)) (inLoss (53)) treeCert_p53 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(53 : Int))) = 0x40240048001200000 := by rfl
  have hA : (Nat.land 0x40240048001200000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x40240048001200000 = [21,24,39,42,54,57,66] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p53
  refine checkForSCertLoop_cons checkHp0_p53_21 ?_
  refine checkForSCertLoop_cons checkHp0_p53_24 ?_
  refine checkForSCertLoop_cons checkHp0_p53_39 ?_
  refine checkForSCertLoop_cons checkHp0_p53_42 ?_
  refine checkForSCertLoop_cons checkHp0_p53_54 ?_
  refine checkForSCertLoop_cons checkHp0_p53_57 ?_
  refine checkForSCertLoop_cons checkHp0_p53_66 ?_
  rfl

def hp0Cert_p54_0 : List (List CertTree) :=
[[],[(P 0x9189)],[(P 0x898685),(P 0x938f8e8b868581807d)],[(P 0x928d83),(P 0x8b888786838280),(P 0x8e8d868582807e)],[(P 0x898581807c7b7776),(P 0x7f78776f6e),(P 0xa09d9291908d8c8682807774706e6a686765)],[(B 0xa785837b76 26 (P 0x827d) (P 0x927d)),(P 0x80),(P 0x8180)],[(P 0x837f7d75),(P 0x7d),(P 0x7f7d)],[(P 0x837a716c6b6a686765),(P 0x7a757371)]]

theorem checkHp0_p54_0 : checkHp0Cert (54) 0x20008040104020821 0 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [5,11,17,26,32,42,51,65] hp0Cert_p54_0 = true := by rfl

def hp0Cert_p54_5 : List (List CertTree) :=
[[(B 0x9384837b6c6a64 17 (B 0x86736f69 32 (P 0x8276) (B 0x88827e7876 26 (P 0x7c) (X 0x81 LeafCert.inExtraK0))) (B 0x6f69 32 (P 0xa18d8c88857e77767367) (B 0xa1918e8c887e7367 26 (P 0x7c) (P 0x8b7c72)))),(P 0x8f8d8a85817b787673706f6c6a),(K 0x918e8b8782817e7d7c7b76736f),(B 0x8f8c807b776e6c6a 17 (P 0x8d887e767369) (P 0x78767369))],[(B 0xa9938c8475736a 42 (B 0x887b726c 17 (P 0x6f) (P 0x8e)) D),(P 0xa092bba9897b757372)],[(B 0x80716e5f5e585655 42 (P 0x8d817e7d7b7a76706f6c6b5d) D),(B 0x93918e878071635f5e 42 (B 0x8f7f6f6c6b64605d 32 (P 0x61) (K 0x67)) D),(B 0x817e7b7a72716f6e6d6c6b6a6463605f5e 32 (P 0x61) (K 0x67)),(P 0x8883807574716e6664635f5e58575655)]]

theorem checkHp0_p54_5 : checkHp0Cert (54) 0x20008040104020821 5 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [11,17,26,32,42,51,65] hp0Cert_p54_5 = true := by rfl

def hp0Cert_p54_11 : List (List CertTree) :=
[[(B 0xa28a89847b7672706f6d6c 26 (P 0x91908e827e) (B 0x918e828178 32 (P 0x7c) (X 0x88 LeafCert.inExtraK0))),(P 0x8784827461),(B 0x8d8c8b84817f7e7c7b77766664635e5d 26 D (K 0))],[(B 0x93847e75706f6a 32 (P 0x92857f7673) (P 0x919088878578)),(P 0x8e8a84837b7a76756c6966)]]

theorem checkHp0_p54_11 : checkHp0Cert (54) 0x20008040104020821 11 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [17,26,32,42,51,65] hp0Cert_p54_11 = true := by rfl

def hp0Cert_p54_17 : List (List CertTree) :=
[[(B 0xa99391908a8682817b74726f 32 D (K 0x87)),(P 0x918f8887858281807f7e7b7876)],[(P 0xa19d928f8d7f7e77767570),(P 0x857d7c7b767572706f5d5b55)],[(P 0x85807c7a76),(B 0xa68d807f7e787671706f6a67 42 (P 0x7b6c) D),(P 0x8d8a817b7a78767371706f6e6c6b6a),(P 0x807a7472716e6a676463)]]

theorem checkHp0_p54_17 : checkHp0Cert (54) 0x20008040104020821 17 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [26,32,42,51,65] hp0Cert_p54_17 = true := by rfl

def hp0Cert_p54_26 : List (List CertTree) :=
[[(K 0x92908e8c8b8a8785817f7e7c7b6e6d6c6a6664605e5d5b)],[(B 0xa18e8d8b7f7e7c 42 (P 0x8885) D),(P 0x8e8a888785826b6a6966)],[(P 0x767371706f6d6b6a676461605f5e),(K 0x8f8381807f7c7a787372716e6d),(P 0x8987807f7c7473716e6d6a)]]

theorem checkHp0_p54_26 : checkHp0Cert (54) 0x20008040104020821 26 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [32,42,51,65] hp0Cert_p54_26 = true := by rfl

def hp0Cert_p54_32 : List (List CertTree) :=
[[],[(P 0x8a898785826e65)],[(P 0x7b7a78737170)]]

theorem checkHp0_p54_32 : checkHp0Cert (54) 0x20008040104020821 32 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [42,51,65] hp0Cert_p54_32 = true := by rfl

def hp0Cert_p54_42 : List (List CertTree) :=
[[],[(P 0x8c8b8985)]]

theorem checkHp0_p54_42 : checkHp0Cert (54) 0x20008040104020821 42 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [51,65] hp0Cert_p54_42 = true := by rfl

def hp0Cert_p54_51 : List (List CertTree) :=
[]

theorem checkHp0_p54_51 : checkHp0Cert (54) 0x20008040104020821 51 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [65] hp0Cert_p54_51 = true := by rfl

def hp0Cert_p54_65 : List (List CertTree) :=
[]

theorem checkHp0_p54_65 : checkHp0Cert (54) 0x20008040104020821 65 (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) [] hp0Cert_p54_65 = true := by rfl

def treeCert_p54 : List (List (List CertTree)) := [hp0Cert_p54_0,hp0Cert_p54_5,hp0Cert_p54_11,hp0Cert_p54_17,hp0Cert_p54_26,hp0Cert_p54_32,hp0Cert_p54_42,hp0Cert_p54_51,hp0Cert_p54_65]

theorem checkTree_p54 : checkForSCert (54) (inExtraK0 (54)) (inExtra (54)) (inLoss (54)) treeCert_p54 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(54 : Int))) = 0x20008040104020821 := by rfl
  have hA : (Nat.land 0x20008040104020821 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x20008040104020821 = [0,5,11,17,26,32,42,51,65] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p54
  refine checkForSCertLoop_cons checkHp0_p54_0 ?_
  refine checkForSCertLoop_cons checkHp0_p54_5 ?_
  refine checkForSCertLoop_cons checkHp0_p54_11 ?_
  refine checkForSCertLoop_cons checkHp0_p54_17 ?_
  refine checkForSCertLoop_cons checkHp0_p54_26 ?_
  refine checkForSCertLoop_cons checkHp0_p54_32 ?_
  refine checkForSCertLoop_cons checkHp0_p54_42 ?_
  refine checkForSCertLoop_cons checkHp0_p54_51 ?_
  refine checkForSCertLoop_cons checkHp0_p54_65 ?_
  rfl

def hp1Cert_p56_9_15 : List CertTree :=
[]

theorem checkHp1_p56_9_15 : checkKAll (56) (80) 9 15 (Nat.land 0x1048008041208200 (rangeMask 9 15)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 15)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_15 = true := by rfl

def hp1Cert_p56_9_21 : List CertTree :=
[]

theorem checkHp1_p56_9_21 : checkKAll (56) (86) 9 21 (Nat.land 0x1048008041208200 (rangeMask 9 21)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_21 = true := by rfl

def hp1Cert_p56_9_24 : List CertTree :=
[(P 0xa69d9493918e8b888785817f7e7b7572706f6d6c),(B 0x8b88827f7370 15 (X 0x948e6c LeafCert.inExtraK0) (X 0xaca9a69d97948e7b78756f6c69 (LeafCert.neither [35,39] [(2,[(14,-1)])] [35,39] [[(2,1),(5,-1),(14,1),(32,1),(35,1),(54,1),(66,1),(72,1),(81,-1),(87,1)],[(2,-1),(5,1),(14,-1),(32,-1),(39,1),(47,1),(50,1),(51,1),(66,-1),(72,-1),(81,1),(87,-1)]] 0x4c808800000000 1 [])))]

theorem checkHp1_p56_9_24 : checkKAll (56) (89) 9 24 (Nat.land 0x1048008041208200 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_24 = true := by rfl

def hp1Cert_p56_9_30 : List CertTree :=
[(B 0x948e8b8a88827f 21 (P 0x8481) (P 0x8781)),(B 0x93918e8b88827f7573 15 (P 0xa39a948d847b) (P 0x8784817e7b78)),(B 0x94918e8a88827f 21 (X 0x81 LeafCert.inExtraK0) (P 0x8481))]

theorem checkHp1_p56_9_30 : checkKAll (56) (95) 9 30 (Nat.land 0x1048008041208200 (rangeMask 9 30)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 30)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_30 = true := by rfl

def hp1Cert_p56_9_39 : List CertTree :=
[(B 0x8e8b88857f76706d6a 30 (B 0xa0916c 24 (P 0x7b72) (B 0x72 21 (P 0x8d84756f) (P 0x84756f))) (B 0x918a7b6c 21 (P 0x7e) (B 0 24 (P 0x87) (K 0)))),(P 0x8e8b8887857f7c78757370),(B 0xb294918e8b8a88857f73706d 21 (P 0x6f) (P 0x7e75))]

theorem checkHp1_p56_9_39 : checkKAll (56) (104) 9 39 (Nat.land 0x1048008041208200 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_39 = true := by rfl

def hp1Cert_p56_9_51 : List CertTree :=
[(B 0x6d6a64615e5b5a 30 (B 0xaf8b8a88857f7c737066 24 (B 0x8d78 21 (B 0 39 (P 0x756f) (P 0x756f)) (B 0 39 (P 0x877e726f) (P 0x846f))) (P 0x938e8d7872)) (B 0x918a8566 24 (B 0xb28d887f7c737060 21 (B 0 39 (P 0x756f) (P 0x756f)) (B 0 39 (P 0x847e726f) (P 0x847e6f))) (B 0x938d7f7b737260 21 (P 0x887c76) (B 0xb28e76 39 (P 0x8882) (P 0x7e70))))),(B 0x8b7c7572 24 (P 0x87aca693908e73) (P 0x8d84827f7873)),(B 0x736d6a696463 21 (P 0xa9a08e8d8baba69388827c70) (B 0x8eaba99390847c756c 30 (P 0x8d) (K 0x7e78))),(B 0xaba8a2918b7c7572 24 (P 0x78) (P 0x81))]

theorem checkHp1_p56_9_51 : checkKAll (56) (116) 9 51 (Nat.land 0x1048008041208200 (rangeMask 9 51)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_51 = true := by rfl

def hp1Cert_p56_9_54 : List CertTree :=
[(B 0x91706d6a 30 (P 0x827b) (B 0xb8b5b28a 21 (P 0x847e7c76) (B 0x7e7c76 24 D (P 0x7f)))),(B 0x7c7673706a64615e5b 30 (B 0x9d94938e8b8a8885827f5a 39 (P 0x7e7b78756c) (P 0x7e7b78756c)) (B 0x8bac9d8e8a877f7869665d5a 24 D (B 0xa694816f 39 D (K 0)))),(B 0x817bc7c1b8948e8d8b8885847f7c7673706d6a6461605e5b58 30 (P 0x5a) (K 0)),(P 0xb59d94938e8b8a8885827f7c7673706d6a665e5d5b),(B 0x90b894938e8d8b85847f7c7673706d6a6461605e58 30 (P 0x6f5d5a) (X 0x5d5a LeafCert.inExtraK0)),(B 0x6d6a64615e5b584e 15 (B 0xa3a09d9a9493918e8b88857f7c7370 21 (P 0xb5afaca984) (B 0x51 30 (B 0x5a 24 (P 0x817e7b) (B 0x7b66 39 (P 0x60) (P 0x54))) (P 0x786c5a))) (B 0x85737069574b 24 (P 0x948e8d8b887f7c) (B 0x8e7c 21 (P 0x8d8b887f6f) (P 0x8daba29f906f))))]

theorem checkHp1_p56_9_54 : checkKAll (56) (119) 9 54 (Nat.land 0x1048008041208200 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_54 = true := by rfl

def hp1Cert_p56_9_60 : List CertTree :=
[(B 0x8a6c6a6461 21 (P 0x8b8785847e7c75706f66) (B 0x76 51 (B 0x706d63 39 (P 0x847f75) (B 0 24 (B 0x88817f 30 (P 0x938e8d78) (P 0x7e786f)) (P 0x8584817f7c7269))) (P 0x938e85baaba29181726d63))),(P 0xaea693908b81787572),(B 0x9381726d6c 39 (B 0x827370 15 (B 0 30 (P 0x7e6f) (P 0x948e8d87)) (B 0 30 (X 0 (LeafCert.neitherK0 [(81,[(-1,1),(6,1),(14,-1),(20,2),(21,1),(27,1)]),(66,[(-1,-1),(14,-1),(20,1)]),(59,[(-1,1)]),(44,[(14,1)]),(29,[(5,1)]),(51,[(6,-1)])])) (P 0x7e6f))) (B 0x8270c0b784 15 (B 0 30 (X 0x87 (LeafCert.inExtraNotLoss 0x1000004040008100020000000 1 [(-16,-1),(6,-1)])) (P 0x7e6f)) (B 0 30 (P 0x7e6f) (P 0x8d877e)))),(P 0x9188817f737270),(P 0x84817f737270),(B 0x6d6c 21 (P 0x7573676664) (B 0 15 (P 0x93918a847675) (B 0xc6ae8a76 24 (P 0xb89c9388857f73706a) (B 0x93887f73726a69 39 (B 0x8170 30 (P 0x6f) (X 0 LeafCert.inExtraK0)) (B 0x908481 30 D (K 0)))))),(B 0x8a6c6a6461 21 (B 0xb4917c 51 (B 0x88857f63 24 (B 0 39 (B 0 30 (X 0 LeafCert.inExtraK0) (P 0x7e726f)) (P 0x93908e75)) (P 0x938e72)) (B 0x88817263 24 (B 0xc19084 39 (P 0x75) (B 0x8b 30 (X 0 LeafCert.inExtraK0) (P 0x6f))) (B 0x90847f69 30 (P 0x7e) (B 0 39 (P 0x6f) (X 0 LeafCert.inExtraK0))))) (P 0x918d847e787675706f66))]

theorem checkHp1_p56_9_60 : checkKAll (56) (125) 9 60 (Nat.land 0x1048008041208200 (rangeMask 9 60)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_9_60 = true := by rfl

def hp0Cert_p56_9 : List (List CertTree) := [hp1Cert_p56_9_15,hp1Cert_p56_9_21,hp1Cert_p56_9_24,hp1Cert_p56_9_30,hp1Cert_p56_9_39,hp1Cert_p56_9_51,hp1Cert_p56_9_54,hp1Cert_p56_9_60]

theorem checkHp0_p56_9 : checkHp0Cert (56) 0x1048008041208200 9 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [15,21,24,30,39,51,54,60] hp0Cert_p56_9 = true := by
  unfold hp0Cert_p56_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_9_60 ?_
  rfl

def hp1Cert_p56_15_21 : List CertTree :=
[]

theorem checkHp1_p56_15_21 : checkKAll (56) (92) 15 21 (Nat.land 0x1048008041208200 (rangeMask 15 21)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_15_21 = true := by rfl

def hp1Cert_p56_15_24 : List CertTree :=
[(X 0xaca39d9493918e8a888582817f7b7876 (LeafCert.neither [29] [(35,[(11,1)])] [35] [[(29,1),(32,-1),(35,2),(44,1),(51,1),(54,-1),(57,2),(66,1)]] 0 1 [(11,2)]))]

theorem checkHp1_p56_15_24 : checkKAll (56) (95) 15 24 (Nat.land 0x1048008041208200 (rangeMask 15 24)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_15_24 = true := by rfl

def hp1Cert_p56_15_30 : List CertTree :=
[(K 0x8d877e756fc1b293908e8a858482817f7b7672706c),(X 0x7eb2a09391908e858482817f76757372706f6c (LeafCert.neitherK0 [(44,[(2,2),(14,-2),(20,2),(27,-1)]),(47,[(-16,-2),(14,-1),(20,3)]),(5,[(-16,-1),(20,1)]),(14,[(-16,1)])]))]

theorem checkHp1_p56_15_30 : checkKAll (56) (101) 15 30 (Nat.land 0x1048008041208200 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_15_30 = true := by rfl

def hp1Cert_p56_15_39 : List CertTree :=
[(B 0xa0918b88857f7c76706a6463 24 (B 0x93817b726c 30 (P 0x8778) (X 0x7e LeafCert.inExtraK0)) (B 0xb5a39d9c9493908481726c 30 (P 0x6660) (K 0x60))),(P 0x918e8d8b8a888584817f7876757372706c6a666463),(P 0x908e8d8b8a888584817f76757372706c666463)]

theorem checkHp1_p56_15_39 : checkKAll (56) (110) 15 39 (Nat.land 0x1048008041208200 (rangeMask 15 39)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_15_39 = true := by rfl

def hp1Cert_p56_15_51 : List CertTree :=
[(B 0x766a646152 30 (B 0x918a857f7c706d5a 39 (B 0 24 (X 0x887872 LeafCert.inExtraK0) (P 0x908e88848172)) (P 0x8475)) (B 0x918a85 39 (B 0x63d38b5d 24 (X 0x887c6d6c6054 (LeafCert.neitherK0 [(87,[(-10,-1),(-7,1),(-4,1),(20,-1)]),(81,[(-10,-1),(2,-1)]),(72,[(-16,-1),(-7,1),(-4,2),(5,-1),(14,-1)]),(50,[(-16,-2),(-4,2),(-1,1)]),(44,[(-16,-1),(-7,1),(-4,1)]),(35,[(-16,1),(-7,-2)]),(5,[(-7,-1)]),(57,[(5,1)])])) (X 0x948887817e7c7b78726c666054 LeafCert.inExtraK0)) (P 0x93908e8875bdab948b827c7063605d57))),(B 0x85766d6a64615b 39 (P 0xc7beb8b2a9a3a09d949391908e8b887f7c73) (B 0x9390817c6357 30 (P 0x7b787573726f6c665a) (P 0xc19d948a87847f7e7b75736f66))),(P 0x8d8a8887817f7c76757372706c69),(B 0xa9908b88857c7672706a69645b 30 (P 0x7e7b78736f6c665a) (P 0x93918a877f7b78736c6660))]

theorem checkHp1_p56_15_51 : checkKAll (56) (122) 15 51 (Nat.land 0x1048008041208200 (rangeMask 15 51)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_15_51 = true := by rfl

def hp1Cert_p56_15_54 : List CertTree :=
[(B 0x917c706a67 24 (P 0x8884817f78767269) (B 0x8bb4aca6a390b5b28169 30 D (P 0x7f))),(B 0xc0ab9188847c76757372 39 (P 0x81) (B 0x81 30 D (P 0x8e8785786f))),(P 0x8b877f7c787675737270),(P 0x8b877f7c787675737270),(B 0x64 30 (P 0x8a88857f7c7b7673706a) (B 0x726fc4c18a 21 (P 0x918e8b88857f7c7667) (B 0x7675 39 (P 0x847f7c73) (P 0x8e8b8885847e70))))]

theorem checkHp1_p56_15_54 : checkKAll (56) (125) 15 54 (Nat.land 0x1048008041208200 (rangeMask 15 54)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_15_54 = true := by rfl

def hp1Cert_p56_15_60 : List CertTree :=
[(B 0x6a6461 39 (B 0x7eb5b4a6918b7c73706c 24 (B 0x7f 51 (B 0 30 (P 0x78) (X 0 LeafCert.inExtraK0)) (P 0x72)) (B 0x9390 51 D (P 0x81))) (B 0x8b8a6c 30 (B 0xb485847c757370 24 (P 0x877f) (P 0x9390)) (B 0xbb75 24 (B 0x9493767370 51 D (P 0x6d66)) (P 0x7fbab4b2ac9390847c73)))),(B 0x6d64 21 (B 0xaba9a69391887b7672706a61 39 (P 0x8e8b75) (B 0x7875 30 (K 0) (P 0x6f))) (B 0xb4aba2908a81cac1beb77c7b725d 39 (P 0x84757067) (B 0x94bb9384786a 30 D (K 0)))),(B 0xa091826461 21 (B 0x7670 24 (B 0x7f72 39 (X 0x8d87848169c49f906c LeafCert.inExtraK0) (P 0x817563)) (B 0 39 (P 0xaba69f9c939088878163) (P 0xb5b2acaba58d8b878481))) (B 0x6c665d 39 (B 0xcaa5908b767570 24 (K 0x8d847f786f69) (P 0x848163)) (B 0x60 24 (P 0x938d8785817f766a6963) (X 0x76 (LeafCert.inExtraNotLoss 0x20000100810104080c000820004000 1 [(-16,3),(-10,-2),(-1,-2),(6,-1),(12,-1),(27,2)]))))),(B 0x91737063 24 (P 0x7f) (P 0x7f)),(B 0xc66d 21 (B 0xab91887b7672706a61 39 (B 0x9381 30 (P 0x8e8d8b87) (X 0x78 LeafCert.inExtraK0)) (P 0x9d938b848175)) (B 0x8acac1be7b725d 39 (P 0x84817c75706a67) (P 0x9391908884817c6a))),(B 0x8bb4ae918a8475706c6361 51 (P 0x8e857f) (P 0x9390))]

theorem checkHp1_p56_15_60 : checkKAll (56) (131) 15 60 (Nat.land 0x1048008041208200 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (56))))) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) hp1Cert_p56_15_60 = true := by rfl

def hp0Cert_p56_15 : List (List CertTree) := [hp1Cert_p56_15_21,hp1Cert_p56_15_24,hp1Cert_p56_15_30,hp1Cert_p56_15_39,hp1Cert_p56_15_51,hp1Cert_p56_15_54,hp1Cert_p56_15_60]

theorem checkHp0_p56_15 : checkHp0Cert (56) 0x1048008041208200 15 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [21,24,30,39,51,54,60] hp0Cert_p56_15 = true := by
  unfold hp0Cert_p56_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_15_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_15_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_15_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_15_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_15_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p56_15_60 ?_
  rfl

def hp0Cert_p56_21 : List (List CertTree) :=
[[],[(P 0xa6a39d9a9493918e8b8a8582817f7c7b726f6c6a63)],[(B 0x8b88857f7c73706c6a63 30 (P 0x908e8a87847b78756966) (K 0xa69a97948e8d877b787566))],[(B 0xab827c706d6a67645857 30 (P 0x908a857e7b6f5a) (B 0x857b6966 39 (X 0x908d8b887e726f605d LeafCert.inExtraK0) (P 0x908d8884817e7875726f6c635d)))],[(B 0x94938e8b8885827f7c76706d6a67615d5b 30 (P 0x8a787269635a) (P 0x7b78756966)),(B 0x8a7c76736a67 24 (P 0x81b8a5887f69) D),(B 0x8a7c76706c6a61 24 (P 0x908e8dbbb875c4b2a694878569) D)],[(B 0x73706c6a6764 54 (P 0x63) (B 0x8b76 51 (P 0xa39d9493908e8885827f7c) (B 0x7f7c69 39 (P 0x9390858482817572) (P 0x90858482817572)))),(B 0x877e7c7b767573706c6a6967 39 (P 0x8481) (P 0x8b8884)),(P 0x7270),(B 0x877e7c7b767573706c6a6967 39 (X 0x918b88 LeafCert.inExtraK0) (P 0x8481)),(B 0xb4918a7c 39 (B 0 51 (B 0x8881 30 (P 0x7f7e78) (P 0x94938e8d)) (P 0x888481)) (B 0x8b84 51 (P 0x8e888781) (P 0x9390)))]]

theorem checkHp0_p56_21 : checkHp0Cert (56) 0x1048008041208200 21 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [24,30,39,51,54,60] hp0Cert_p56_21 = true := by rfl

def hp0Cert_p56_24 : List (List CertTree) :=
[[],[(P 0x8a887b)],[(B 0x85827f7c7b736d6a69 39 (X 0x9c93908d8b847e LeafCert.inExtraK0) (P 0x9493918e817e)),(K 0xa29493908e8d8b84827f7e7c7b7573726d6c6967666463)],[(B 0x8e8a8885827f7c7672706d6a69 39 (P 0x8d878481756f) (X 0x8481756f (LeafCert.neither [29] [(81,[(-1,-1)])] [81] [[(29,1),(35,1),(47,-1),(57,-1),(59,1),(65,-1),(71,1),(77,-1),(81,2),(87,-1),(105,1)]] 0 1 [(-1,-1)]))),(B 0x7f6d6a69 39 (B 0xa293918b847c73 30 (P 0xa99d908e8a85826f) (P 0x857e7b6f66)) (B 0xa5939072bba99c918b847c75 30 (P 0x7870) (P 0x8d827e)))],[(B 0x85827f7c767370 51 (B 0x8872 39 (P 0x94938d87) (P 0x8d847e78)) (P 0x938e888172)),(B 0x9382817f7c76737270 30 (P 0x8d8887) (P 0x847e75)),(B 0xc17b76726c64605d 30 (B 0x888584827f7c 39 (X 0x8781 LeafCert.inExtraK0) (P 0x8781)) (B 0x8a8584736f 39 (P 0x82817f7e7c61) (P 0xaba291908782817e7c786a))),(P 0x84827f757370)]]

theorem checkHp0_p56_24 : checkHp0Cert (56) 0x1048008041208200 24 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [30,39,51,54,60] hp0Cert_p56_24 = true := by rfl

def hp0Cert_p56_30 : List (List CertTree) :=
[[(P 0x8d8887858482817f7e7c),(K 0x8e8887858482817f7e7c),(B 0xa58b8a827f7c7673706c6a6664 51 (B 0x90847b69 39 (P 0x8d) (P 0x81)) (P 0x9390847269))]]

theorem checkHp0_p56_30 : checkHp0Cert (56) 0x1048008041208200 30 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [39,51,54,60] hp0Cert_p56_30 = true := by rfl

def hp0Cert_p56_39 : List (List CertTree) :=
[[(P 0x91908a88878584827b),(B 0x948e8b8a8885827f 51 (X 0x81 LeafCert.inExtraK0) (P 0x8481))]]

theorem checkHp0_p56_39 : checkHp0Cert (56) 0x1048008041208200 39 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [51,54,60] hp0Cert_p56_39 = true := by rfl

def hp0Cert_p56_51 : List (List CertTree) :=
[[(X 0x949391908e8a88 LeafCert.inExtraK0)]]

theorem checkHp0_p56_51 : checkHp0Cert (56) 0x1048008041208200 51 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [54,60] hp0Cert_p56_51 = true := by rfl

def hp0Cert_p56_54 : List (List CertTree) :=
[[]]

theorem checkHp0_p56_54 : checkHp0Cert (56) 0x1048008041208200 54 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [60] hp0Cert_p56_54 = true := by rfl

def hp0Cert_p56_60 : List (List CertTree) :=
[]

theorem checkHp0_p56_60 : checkHp0Cert (56) 0x1048008041208200 60 (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) [] hp0Cert_p56_60 = true := by rfl

def treeCert_p56 : List (List (List CertTree)) := [hp0Cert_p56_9,hp0Cert_p56_15,hp0Cert_p56_21,hp0Cert_p56_24,hp0Cert_p56_30,hp0Cert_p56_39,hp0Cert_p56_51,hp0Cert_p56_54,hp0Cert_p56_60]

theorem checkTree_p56 : checkForSCert (56) (inExtraK0 (56)) (inExtra (56)) (inLoss (56)) treeCert_p56 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(56 : Int))) = 0x1048008041208200 := by rfl
  have hA : (Nat.land 0x1048008041208200 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1048008041208200 = [9,15,21,24,30,39,51,54,60] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p56
  refine checkForSCertLoop_cons checkHp0_p56_9 ?_
  refine checkForSCertLoop_cons checkHp0_p56_15 ?_
  refine checkForSCertLoop_cons checkHp0_p56_21 ?_
  refine checkForSCertLoop_cons checkHp0_p56_24 ?_
  refine checkForSCertLoop_cons checkHp0_p56_30 ?_
  refine checkForSCertLoop_cons checkHp0_p56_39 ?_
  refine checkForSCertLoop_cons checkHp0_p56_51 ?_
  refine checkForSCertLoop_cons checkHp0_p56_54 ?_
  refine checkForSCertLoop_cons checkHp0_p56_60 ?_
  rfl

end Gk04
