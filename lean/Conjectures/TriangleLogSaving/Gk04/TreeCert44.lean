import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p45_2_9 : List CertTree :=
[(P 0x89)]

theorem checkHp1_p45_2_9 : checkKAll (45) (56) 2 9 (Nat.land 0x582100c840924204224 (rangeMask 2 9)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_9 = true := by rfl

def hp1Cert_p45_2_14 : List CertTree :=
[(P 0x8e8b89),(P 0x83)]

theorem checkHp1_p45_2_14 : checkKAll (45) (61) 2 14 (Nat.land 0x582100c840924204224 (rangeMask 2 14)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 14)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_14 = true := by rfl

def hp1Cert_p45_2_21 : List CertTree :=
[(B 0xaa8784827f78 9 (P 0x8e7c) D),(P 0x83827e7b)]

theorem checkHp1_p45_2_21 : checkKAll (45) (68) 2 21 (Nat.land 0x582100c840924204224 (rangeMask 2 21)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 21)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 21)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_21 = true := by rfl

def hp1Cert_p45_2_26 : List CertTree :=
[(B 0x8a8986827f7d78 9 (P 0x8374) D),(P 0x7e7d7c7675),(P 0x8682807f7d7c7675)]

theorem checkHp1_p45_2_26 : checkKAll (45) (73) 2 26 (Nat.land 0x582100c840924204224 (rangeMask 2 26)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_26 = true := by rfl

def hp1Cert_p45_2_29 : List CertTree :=
[(B 0x8d817c787571706d 9 (P 0x836e) D),(B 0xa08785b2958d817c757170 9 (P 0x6e) D)]

theorem checkHp1_p45_2_29 : checkKAll (45) (76) 2 29 (Nat.land 0x582100c840924204224 (rangeMask 2 29)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_29 = true := by rfl

def hp1Cert_p45_2_32 : List CertTree :=
[(B 0x89847877766f 9 (P 0x6e) D),(P 0x9a8c8a7d7c77756f),(B 0x867766 9 (P 0x7e7d76756f6e65) D),(B 0x7776716f 9 (P 0x6e) D)]

theorem checkHp1_p45_2_32 : checkKAll (45) (79) 2 32 (Nat.land 0x582100c840924204224 (rangeMask 2 32)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_32 = true := by rfl

def hp1Cert_p45_2_35 : List CertTree :=
[(B 0x8c786b66 9 (P 0x68) D),(P 0x81),(B 0x6b66 9 (P 0x817d6e6862) D),(B 0x8c776b66 9 (P 0x68) D)]

theorem checkHp1_p45_2_35 : checkKAll (45) (82) 2 35 (Nat.land 0x582100c840924204224 (rangeMask 2 35)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_35 = true := by rfl

def hp1Cert_p45_2_42 : List CertTree :=
[(B 0x817875 14 (P 0x8e7b) (P 0x857b)),(P 0x817d6e69),(B 0x7e726f 29 (P 0x8a) (B 0x7b6d 26 (P 0x7c70) (B 0 9 (B 0x9d8d8376 21 (K 0) (P 0x73)) (B 0x8d7c76 21 (P 0x73) (K 0x75))))),(P 0x85),(B 0x7b7a726f 21 (P 0x73) (B 0x8d7c75 9 (P 0x74) (B 0x8376 26 (P 0x70) (K 0)))),(B 0x7d74726f69 21 (P 0x817a75) (B 0x8f8175 26 (P 0x70) (B 0 32 D (B 0 14 (B 0x6c 29 D (K 0x7b)) (B 0x6c 29 (K 0x7b6d) (K 0x7b6d))))))]

theorem checkHp1_p45_2_42 : checkKAll (45) (89) 2 42 (Nat.land 0x582100c840924204224 (rangeMask 2 42)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_42 = true := by rfl

def hp1Cert_p45_2_50 : List CertTree :=
[(P 0x8175),(B 0x7d726f6e69666561 21 (P 0x7a756b) (B 0x8075 35 D (B 0x67 26 (P 0x78) (B 0 32 D (B 0 14 (B 0x64 29 D (K 0x73)) (B 0x64 29 (K 0x736d) (K 0x736d)))))))]

theorem checkHp1_p45_2_50 : checkKAll (45) (97) 2 50 (Nat.land 0x582100c840924204224 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_50 = true := by rfl

def hp1Cert_p45_2_51 : List CertTree :=
[(B 0x6657 9 (P 0x8c706a67646261605f58) (B 0x5e5b58 42 (B 0x756f64636160 14 (B 0xb6ad8e6d67 29 (P 0x81) (P 0x8881)) (P 0x85837b706d6c67)) D)),(B 0x78746e656462615f5e5b 29 (B 0x8a7c 14 (P 0x88) (P 0x72)) (P 0x817c)),(B 0x69666461 26 (P 0x8e9c867870) (B 0x6f 21 (P 0x8e8b8a89877a) (B 0 32 (P 0x78736d6a) (B 0 29 (B 0x7fb28d8a8371 14 D (B 0x72 35 (K 0x7667) (K 0x7667))) (B 0xb28a837f 14 (B 0x7c7b6c63 35 (K 0x7667) (K 0x7667)) (B 0x857c7b63 35 (K 0x7667) (K 0x7667))))))),(B 0x665c5b5754 9 (P 0x89746e696864635f5e59) (B 0x7dc1beba836e58 35 (P 0x76706763) (B 0x67 42 (B 0x69 21 (P 0x74726f6b) (B 0x8f80 26 (P 0x6f60) (B 0x896f 32 D (B 0 14 (B 0x63 29 D (K 0x72)) (B 0x63 29 (K 0x726d) (K 0x726d)))))) D)))]

theorem checkHp1_p45_2_51 : checkKAll (45) (98) 2 51 (Nat.land 0x582100c840924204224 (rangeMask 2 51)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 51)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_51 = true := by rfl

def hp1Cert_p45_2_60 : List CertTree :=
[(B 0x5755524e4c 9 (P 0x8b836e6d6766656462615d5b4f) (B 0x5e58 51 (B 0xb8b2846664615d5b 14 (P 0xbf8e63) (P 0x8e63)) (B 0x51 14 (P 0xa7a19e8e6766646361605d5b) (B 0 32 (B 0x7766 26 (P 0x8684756d) (B 0x8b84806d60 35 (P 0x877f7e787573) (P 0x61))) (B 0x7566 35 (B 0xbebba28d8c 21 (P 0x6a67605d5b) (P 0x8482817e73)) (B 0x8e6461 21 (P 0xb0a9a38481807e736e) (B 0xac817e5b 42 (P 0x6c6963605d5a) (P 0x9d9a8b8870695d)))))))),(P 0x766e6d656462),(P 0x87817e7b75726f6c696766636160),(B 0x846e6d5e5d 26 (P 0x6a) (P 0x8982817e7c767372706a60)),(P 0xaba2867875726f6a),(P 0x7a76716f),(P 0x7f7c7372706f6e6d696766),(P 0x9b8f8c877e7d7874706f6d6b69),(B 0xb9b8b66c5e5d 26 (P 0x7d7872706f6a) (B 0x6f 29 (P 0x7b7a7671) (B 0x837b76726d 21 (P 0x8782) (P 0x73)))),(B 0x5d5c5857 14 (P 0x6354) (B 0x5e 29 (P 0x807d7a766d6766656463) (B 0x67 42 (P 0xb6b18988837b7a76726d6c5a) (P 0x8e8c8a897a76726d5a)))),(B 0x84665d 35 (P 0x7472706b60) (B 0xb88c 14 (P 0x83817e786f6c69635e) (B 0x5e 32 (P 0x7e767570) (B 0x7c 29 (P 0x8576b2a7a48d8371) (B 0x76bbb283 26 (P 0x7f78) (P 0x978e78))))))]

theorem checkHp1_p45_2_60 : checkKAll (45) (107) 2 60 (Nat.land 0x582100c840924204224 (rangeMask 2 60)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_60 = true := by rfl

def hp1Cert_p45_2_65 : List CertTree :=
[(B 0x6158564f4d 60 (P 0x89846b66645f5d57) (B 0x7557 26 (P 0xb2867a71706e605e) (B 0x78 42 (P 0xb9ae867a6f) (B 0x7a6f 9 (P 0x817062605f5e59) D)))),(P 0x817a7574716a626160),(B 0x5652514d 42 (B 0xb1ae9c866c5f5e5b54 26 (P 0x6f6a61) (B 0x6f61 21 (P 0x5c) (B 0x6b 29 D (B 0x7b 50 D (B 0x58 35 D (B 0x81 32 D (B 0 51 (K 0x6657) (K 0x6657)))))))) D),(P 0x8775716e6d),(B 0x8972716f6e6b6966 35 D (B 0x81 26 (P 0x61) (B 0 32 D (B 0 29 (K 0x6d64) (K 0x6d64))))),(B 0x756660575652514d 42 (P 0x69676454) D),(B 0x665f5e5b 21 (P 0x65645c) (B 0xa59c8c6e 42 (B 0x7160 50 D (B 0x8958 26 (P 0x61) (B 0 35 D (B 0x78 32 D (B 0 29 (K 0x6d64) (K 0x6d64)))))) D)),(B 0x846b66645f5d5b58 21 (B 0x89716e 9 (P 0x59) (P 0x806d65)) (P 0x8980716e))]

theorem checkHp1_p45_2_65 : checkKAll (45) (112) 2 65 (Nat.land 0x582100c840924204224 (rangeMask 2 65)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_65 = true := by rfl

def hp1Cert_p45_2_71 : List CertTree :=
[(B 0x6847 9 (B 0x757467636261595753515044 14 (P 0x815e) (P 0x855e)) (B 0x594f 65 (B 0x716151504643 42 (P 0xb9746f) (B 0x7a74 60 (P 0x865d57) D)) (B 0x5243 14 (P 0x8ec1bc81746c6b6764615b58555150) (B 0x554c49 42 (P 0x6f6b67635e5b58c8c5866c) (B 0 60 (B 0x8b7ebfa783655d5748 32 (P 0x847c777666) (P 0x7766)) D))))),(B 0x75746b605b 21 (P 0x7165) (B 0x65 42 (P 0x7a) (P 0x8f))),(B 0x756c685d5957554f4c 42 (P 0x6f6b6a69645b5a) D),(B 0x8475716b68605f595755 42 (P 0x5a) D),(B 0xa37f756b68666059 42 (P 0x695a) D),(B 0x756b686660595755 42 (P 0x6f5a) D),(P 0x837d78726e6b686660595755),(B 0x6859574f4c 32 (P 0x8c8b84777566) (P 0x83665ec4c2bbb48d7775)),(B 0x68564c47 9 (B 0x7574605b595344 21 (P 0x846b65) (P 0x8f6b6a65)) (B 0x594f 21 (P 0x75716b65605f5b5550) (B 0x6b 51 (P 0xadab7d6e6651) (B 0x51 42 (P 0xbfb58a867a7466655b5a) (B 0x897a7465 60 (P 0x695d5b57554e48) D)))))]

theorem checkHp1_p45_2_71 : checkKAll (45) (118) 2 71 (Nat.land 0x582100c840924204224 (rangeMask 2 71)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_71 = true := by rfl

def hp1Cert_p45_2_72 : List CertTree :=
[(B 0x514f4c48 60 (P 0x7b7875726f6c696661605e57) (B 0x4e 65 (B 0x7a7875615e57564d49 9 (P 0x8c746a5b58) (P 0x816d6a5bc75f)) (B 0x615549 9 (P 0x8c8978c7c165625f46) (B 0x5e5b5846 42 (B 0x846c66 14 (P 0x6f) (B 0x7b4b 35 (P 0x8c897864) (P 0x6f60))) D)))),(B 0xc7bc8c756865625f5e59514f4e4c4948 29 (P 0x746c6a5a) (B 0x8a836c 51 (P 0x826a665b) (B 0x6a6654 35 (P 0x7d72) (P 0x8872)))),(B 0x756a63615e 26 (P 0x69) (P 0x948d7e)),(B 0xc7b38461 9 (P 0x59) (P 0x655b)),(B 0x6d665b 14 D (P 0x6c6963)),(P 0x6d),(P 0x7c7675726c6a6663615e),(P 0x7b7675726c6a6663615e),(P 0x816d6a),(B 0x6661 9 (P 0x7a746a625e5b58) (B 0x5e5b58 50 (P 0x897d6e6d6a55) (B 0xb8b5b2af89 14 (P 0x73) (P 0x73)))),(B 0x78756a63615e 26 (P 0x7f7e70) (P 0x69)),(B 0x7a756e6d6a63615f5e5b4d4c4948 21 (P 0x6b) (P 0x8f)),(B 0x75686357 51 (B 0x66 9 (B 0x746259 29 (P 0x6d) (P 0x6c)) (P 0x7459)) (P 0x8966))]

theorem checkHp1_p45_2_72 : checkKAll (45) (119) 2 72 (Nat.land 0x582100c840924204224 (rangeMask 2 72)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_72 = true := by rfl

def t_p45_2_74_0 : CertTree := (B 0x403f 9 (B 0xd3686662595853514f484441 21 (P 0x504d) (P 0x968d8c84837563615a50)) (B 0x684f44 65 (B 0x776256514d46 60 (P 0x968d84665a57) (B 0x7557 42 (P 0x6f6c) D)) (B 0x56 21 (P 0x6f6357d6d3ca866e655f5c504d) (B 0x4d 51 (P 0xbca080645bcdc787817d776b66655451) (B 0x51 60 (P 0x807e6d645e5bcdc7bfbdb9ab867765574b48) (B 0x787566635748 42 (P 0x6c695d5a) D))))))
theorem ct_p45_2_74_0 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 5 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) false t_p45_2_74_0 = true := by rfl
def t_p45_2_74_1 : CertTree := (B 0x6862535148 5 (P 0x6547) (B 0x6659584f4c 60 (P 0x7d694b) (B 0x8c83756f57 65 (P 0x46) (P 0x524d))))
theorem ct_p45_2_74_1 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 9 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) false t_p45_2_74_1 = true := by rfl
def t_p45_2_74_2 : CertTree := (B 0x776256514d49484644 5 (P 0x6a6864) (B 0x68664f 42 (P 0x706d6c6765615e5b54) (B 0x80 60 (P 0x695a42) D)))
theorem ct_p45_2_74_2 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 14 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) false t_p45_2_74_2 = true := by rfl
def t_p45_2_74_3 : CertTree := (B 0xb08684605f5c5756 5 (P 0x78756a685250) (P 0x87746e6d686750))
theorem ct_p45_2_74_3 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 21 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) false t_p45_2_74_3 = true := by rfl
def t_p45_2_74_4 : CertTree := (B 0x7f756866605756514f4d 35 (P 0x948e8885827c726155) (P 0x8b8582736d6765615b55))
theorem ct_p45_2_74_4 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 26 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) false t_p45_2_74_4 = true := by rfl
def t_p45_2_74_5 : CertTree := (B 0x6f6660585756 42 (P 0x6c695d5a54) D)
theorem ct_p45_2_74_5 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 32 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) false t_p45_2_74_5 = true := by rfl
def t_p45_2_74_6 : CertTree := (B 0x7d756866605756514f4d 42 (P 0x6d5a5554) D)
theorem ct_p45_2_74_6 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 50 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) true t_p45_2_74_6 = true := by rfl
def t_p45_2_74_7 : CertTree := (P 0x8678776e66605756)
theorem ct_p45_2_74_7 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 51 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) true t_p45_2_74_7 = true := by rfl
def t_p45_2_74_8 : CertTree := (B 0x86575649 51 (B 0xbfa98477665b58 5 (P 0x5a) (P 0x806d68)) (B 0x51 5 (B 0x686360524f4c4b 21 (P 0x726f6e6b6a5c4d) (P 0x9f8d7e77746b4d)) (B 0x684f4c4b 21 (P 0x87848076756f6e6b675c4d) (P 0x9c8a77746d654d))))
theorem ct_p45_2_74_8 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 60 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) true t_p45_2_74_8 = true := by rfl
def t_p45_2_74_9 : CertTree := (B 0x6256514d4846443f 21 (P 0x87807774716e65615c47) (B 0 60 (P 0xbfbba9968d8684776866655742) (B 0x77 42 (P 0x897a76716c6866655754) D)))
theorem ct_p45_2_74_9 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 65 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) true t_p45_2_74_9 = true := by rfl
def t_p45_2_74_10 : CertTree := (B 0x6847403f 9 (P 0x5351504f4d4341) (B 0x594f 21 (B 0x756057d3ca86845f5c504d 51 (P 0x51) (P 0xb18d807f726b)) (B 0x4d 65 (B 0x7765625143 42 (P 0xb9807b716c) (B 0x807f71 60 (P 0x5a57) D)) (B 0x43 51 (P 0xab7d776e6b6651) (B 0x6b51 60 (P 0xa58c7f75d3ab8d86776f605d5748) (B 0x7566605748 42 (P 0x6c695b5a) D))))))
theorem ct_p45_2_74_10 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 71 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) true t_p45_2_74_10 = true := by rfl
def t_p45_2_74_11 : CertTree := (B 0x5148 60 D (B 0x6c4e 14 D (B 0x634b 21 (P 0xcf86615c564d) (B 0 9 (P 0x8c83aa818066615f5952d0cfc98a68625344) (B 0xcdb9a99e8662564d44 50 (P 0x6fb7807d4c42) (B 0x8db080 51 (P 0x6954) (P 0x877254)))))))
theorem ct_p45_2_74_11 : checkOneKTree (45) (121) 2 74 0x582100c840924204224 0x4000000000000000004 0x104a0190c321860a4c108964224820 72 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) true t_p45_2_74_11 = true := by rfl
def hp1Cert_p45_2_74 : List CertTree := [t_p45_2_74_0,t_p45_2_74_1,t_p45_2_74_2,t_p45_2_74_3,t_p45_2_74_4,t_p45_2_74_5,t_p45_2_74_6,t_p45_2_74_7,t_p45_2_74_8,t_p45_2_74_9,t_p45_2_74_10,t_p45_2_74_11]

theorem checkHp1_p45_2_74 : checkKAll (45) (121) 2 74 (Nat.land 0x582100c840924204224 (rangeMask 2 74)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_2_74 = true := by
  have hPc : (Nat.land 0x582100c840924204224 (rangeMask 2 74)) = 0x582100c840924204224 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) = 0x4000000000000000004 := by rfl
  have hRem : (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (45))))) = 0x104a0190c321860a4c108964224820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p45_2_74
  refine checkKAll_of_dirs (cs1 := [t_p45_2_74_6,t_p45_2_74_7,t_p45_2_74_8,t_p45_2_74_9,t_p45_2_74_10,t_p45_2_74_11]) (aBits := [5,9,14,21,26,29,32,35]) (bBits := [42,47,50,51,60,65,71,72]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p45_2_74_0 ?_; refine checkKDirList_cons_tree ct_p45_2_74_1 ?_; refine checkKDirList_cons_tree ct_p45_2_74_2 ?_; refine checkKDirList_cons_tree ct_p45_2_74_3 ?_; refine checkKDirList_cons_tree ct_p45_2_74_4 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p45_2_74_5 ?_; refine checkKDirList_cons_skip_dead rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p45_2_74_6 ?_; refine checkKDirList_cons_tree ct_p45_2_74_7 ?_; refine checkKDirList_cons_tree ct_p45_2_74_8 ?_; refine checkKDirList_cons_tree ct_p45_2_74_9 ?_; refine checkKDirList_cons_tree ct_p45_2_74_10 ?_; refine checkKDirList_cons_tree ct_p45_2_74_11 ?_; rfl

def hp0Cert_p45_2 : List (List CertTree) := [hp1Cert_p45_2_9,hp1Cert_p45_2_14,hp1Cert_p45_2_21,hp1Cert_p45_2_26,hp1Cert_p45_2_29,hp1Cert_p45_2_32,hp1Cert_p45_2_35,hp1Cert_p45_2_42,hp1Cert_p45_2_50,hp1Cert_p45_2_51,hp1Cert_p45_2_60,hp1Cert_p45_2_65,hp1Cert_p45_2_71,hp1Cert_p45_2_72,hp1Cert_p45_2_74]

theorem checkHp0_p45_2 : checkHp0Cert (45) 0x582100c840924204224 2 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [5,9,14,21,26,29,32,35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_2 = true := by
  unfold hp0Cert_p45_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_42 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_2_74 ?_
  rfl

def hp1Cert_p45_5_9 : List CertTree :=
[]

theorem checkHp1_p45_5_9 : checkKAll (45) (59) 5 9 (Nat.land 0x582100c840924204224 (rangeMask 5 9)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_9 = true := by rfl

def hp1Cert_p45_5_14 : List CertTree :=
[(P 0x81)]

theorem checkHp1_p45_5_14 : checkKAll (45) (64) 5 14 (Nat.land 0x582100c840924204224 (rangeMask 5 14)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 14)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 14)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_14 = true := by rfl

def hp1Cert_p45_5_21 : List CertTree :=
[]

theorem checkHp1_p45_5_21 : checkKAll (45) (71) 5 21 (Nat.land 0x582100c840924204224 (rangeMask 5 21)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 21)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 21)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_21 = true := by rfl

def hp1Cert_p45_5_26 : List CertTree :=
[(P 0x898483827f7d78)]

theorem checkHp1_p45_5_26 : checkKAll (45) (76) 5 26 (Nat.land 0x582100c840924204224 (rangeMask 5 26)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_26 = true := by rfl

def hp1Cert_p45_5_29 : List CertTree :=
[(P 0x84),(B 0x8e9d8d8a867d787170 9 (P 0x6e) D)]

theorem checkHp1_p45_5_29 : checkKAll (45) (79) 5 29 (Nat.land 0x582100c840924204224 (rangeMask 5 29)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_29 = true := by rfl

def hp1Cert_p45_5_32 : List CertTree :=
[(P 0x848178777672),(B 0x8d8478777169 9 (P 0x8068) D)]

theorem checkHp1_p45_5_32 : checkKAll (45) (82) 5 32 (Nat.land 0x582100c840924204224 (rangeMask 5 32)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_32 = true := by rfl

def hp1Cert_p45_5_35 : List CertTree :=
[(P 0x8a78),(B 0x7d78776b69 9 (P 0x746865) D)]

theorem checkHp1_p45_5_35 : checkKAll (45) (85) 5 35 (Nat.land 0x582100c840924204224 (rangeMask 5 35)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_35 = true := by rfl

def hp1Cert_p45_5_42 : List CertTree :=
[(B 0x786f6260 32 (P 0x7e7c73) (P 0x8d8c847c)),(B 0x896d6c69 32 (P 0x8d84807c7b78777564) (B 0x857564 26 (P 0x8b867876) (B 0x8e8d78 21 (P 0x766f6a) (P 0xa97c6f6a)))),(P 0x7a78767572706f6d6c),(P 0x8b827c7b78767572706f6d6c),(P 0x817f7c7b78),(P 0x89887e7b78767573706e6d6c69),(B 0x706b69 21 (P 0x71) (P 0x958f8c89867d74))]

theorem checkHp1_p45_5_42 : checkKAll (45) (92) 5 42 (Nat.land 0x582100c840924204224 (rangeMask 5 42)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_42 = true := by rfl

def hp1Cert_p45_5_47 : List CertTree :=
[(B 0x8c78686361 32 (P 0x8984776a) (B 0x9c8d846e6a 35 D (P 0x8967))),(B 0x6968605f5b 21 (P 0x65) (P 0x8983807d7a71))]

theorem checkHp1_p45_5_47 : checkKAll (45) (97) 5 47 (Nat.land 0x582100c840924204224 (rangeMask 5 47)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_47 = true := by rfl

def hp1Cert_p45_5_51 : List CertTree :=
[(P 0x8c7570),(B 0xad897b756c6a6966 9 (P 0x7668) D),(B 0x848175747066 26 (P 0x7d69) (P 0x928f8c877f69)),(B 0x84787570 9 (P 0x8c8b817e766e) (P 0x746d)),(P 0x6c),(B 0x7d75747066 26 D (P 0x928f8c878169)),(B 0xad897b756c6a6966 29 (P 0x8173) (P 0x8d84817f)),(P 0x7170)]

theorem checkHp1_p45_5_51 : checkKAll (45) (101) 5 51 (Nat.land 0x582100c840924204224 (rangeMask 5 51)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 51)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_51 = true := by rfl

def hp1Cert_p45_5_60 : List CertTree :=
[(P 0x6261605f5352),(B 0x69 21 (P 0x7a706d6b6a) (B 0x6a 26 (P 0x7e787572706f64) (B 0x70 29 (P 0x817573726c) (B 0x7c72 35 (P 0x8278736d64) (B 0x73 42 (B 0x6d 32 (P 0x847775) (P 0x8e807f)) (P 0x847b6d6c)))))),(B 0x6b615e 26 (P 0xa5a29f868460) (B 0x60 42 (P 0x7a74706f5d) (B 0x84705d 29 (P 0x7b766a63) (P 0xad978f6cbcaca97a6a)))),(P 0xb2afa9a2866f61),(P 0xa48a837a706a),(P 0x9b8f8987827d7873706c6a),(B 0x615e 26 (P 0xb29f866f60) (B 0x706f60 14 (P 0xa08e897e7b6d) (P 0x7e7b6d))),(B 0x69 42 (B 0x70bb896d6c 29 (P 0x7b73) (P 0xa0877b72)) (P 0xa08ebbaf896d6c))]

theorem checkHp1_p45_5_60 : checkKAll (45) (110) 5 60 (Nat.land 0x582100c840924204224 (rangeMask 5 60)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_60 = true := by rfl

def hp1Cert_p45_5_65 : List CertTree :=
[(P 0x847a787468676361),(B 0x71615f 21 (P 0x78746e6b6765) (B 0x6e6b 42 (B 0x807a6c 51 (B 0x897572 26 D (B 0 29 D (B 0 32 D (B 0 35 D (B 0 47 (X 0 LeafCert.inExtraK0) (P 0x67)))))) (P 0x63)) D)),(P 0x7874716e),(P 0x8271),(P 0x968d8375716e6964),(B 0x716b696461605f5b 21 (P 0x65) (B 0x806e 42 (P 0x7b7a6c) (P 0x897a6c)))]

theorem checkHp1_p45_5_65 : checkKAll (45) (115) 5 65 (Nat.land 0x582100c840924204224 (rangeMask 5 65)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_65 = true := by rfl

def hp1Cert_p45_5_71 : List CertTree :=
[(B 0x6e6362615a595453 60 (P 0x6c696057) (B 0x78 21 (P 0x84746b655c) (B 0x8f6b65 32 (P 0x7c747067) (P 0x8d84)))),(B 0x6854504b4746434240 21 (P 0x78716b6a676563615c5b5a595844) (B 0x65 60 (P 0x6c6b60573f) (B 0x6b 42 (B 0x8f86746f6c5a59 51 (P 0x696761605b5848) (P 0x7269615b5851)) D))),(B 0x7875716b63615f5c5a595552 32 (P 0x675b) (P 0x8d89705b)),(B 0x84816b68635450 42 (P 0x72625e5d5a51) D),(B 0x847c78756b68635450 42 (P 0x6c5d51) D),(P 0x716c6b625e5d),(B 0x84746d6b68635450 42 (P 0x725a5951) D),(P 0xab7d756e6b69686361605a5955),(B 0x61605a595755524f4c 32 (P 0x867e7c70696866) (P 0x9c8a6bc4c1bab7b6af77)),(B 0x68615b5954 21 (P 0x87716e6b65635f5c) (B 0x6b65 51 (P 0x897d66) (B 0xbc89 42 (P 0x8b8a837e7b7a746f) (B 0x74 60 (P 0x605a57) D))))]

theorem checkHp1_p45_5_71 : checkKAll (45) (121) 5 71 (Nat.land 0x582100c840924204224 (rangeMask 5 71)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_71 = true := by rfl

def hp1Cert_p45_5_72 : List CertTree :=
[(B 0xd062615e595853514c 32 (P 0x83cbc2b5846f6e6866) (B 0x6e6a 60 (P 0x7c7874686057) (B 0x9c84784e 47 (B 0x8c6c685f 26 (B 0x54 51 (P 0x5b) (P 0x57)) (P 0xab7d)) (P 0x8a8881736c685f)))),(B 0x615e5855514f4c 21 (P 0x8f8c877a78746b6a675f5d5a52) (B 0 60 (B 0x78605d5b5a57 32 (P 0x77756f) (B 0x846a 26 (P 0x7c7367) (P 0x7c73b870))) (B 0x4e 42 (B 0x7b54 32 (P 0x8478bc7769665d) (B 0x6a5d 51 (P 0x7675726963) (P 0x76c4bfb6adaaa7a088))) D))),(P 0x7874706b6a67615f5e5d),(P 0x7875737069),(B 0xbb7a73635e 42 (P 0x6d69) D),(B 0x7877736f6c6661 26 (P 0x8b8a8775) (P 0x8c857f7c7572)),(P 0x7e78736d6c6a696761),(B 0x69bb837d78756d6c615e 26 (P 0x898772) (P 0x70)),(P 0x7875737069),(B 0x78b8b5afaca98661605e5d 32 (P 0x6f) (P 0x7c)),(B 0x7a6e6a67615e 21 (P 0x87746b) (P 0x8f6b)),(B 0x615a514e 32 (P 0x6f6866) (B 0x84 9 (P 0x8a73b4b37c6e655f5e5d59585350) (B 0x7468504f 60 (B 0x8d706057 14 (P 0x896b5e5d) (P 0x7b766a5e5d)) (P 0x89816abfaf8d78))))]

theorem checkHp1_p45_5_72 : checkKAll (45) (122) 5 72 (Nat.land 0x582100c840924204224 (rangeMask 5 72)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_72 = true := by rfl

def hp1Cert_p45_5_74 : List CertTree :=
[(B 0x625954534f4c4b 21 (P 0x746e6a686463) (B 0x635a50 60 (P 0x6c6a6968644e) (B 0x78 51 (P 0x57) (P 0x81)))),(B 0x6d6862585654524f4d4c4b 42 (P 0xb6ad7b71) (B 0x71 60 (P 0x8e7e776c645b5a4e) D)),(B 0x7a6e5eca847865635c5a504f 42 (P 0x5d) D),(B 0xca8678716863615a56 42 (P 0x605d) D),(B 0x8b757069686362 14 (P 0x7f7c766d) (P 0x7f7c7664)),(B 0x82787570696863 42 (P 0x7c605d) D),(P 0xa08e8b757069686362),(P 0x777572706b69686665635a5756),(B 0x5a4f4e4c 14 (P 0x8e8d8a7769686564625e5d5b) (B 0x86655e5655 42 (P 0x7b77716c696864625d) (B 0x716c625d 21 (B 0x8884786a635c4d 35 (P 0x8f825b) (P 0x7472695b)) (P 0x807e7774684d)))),(B 0x6862585654524f4d4c4b 42 (P 0xb6ad7b71) (B 0x71 60 (P 0x89776e6c69645e5b5a4e) D)),(B 0x61474342 9 (P 0x5f535041) (B 0x59 42 (P 0x7b6dbab5b37774685bcdc26f62) (B 0x62 60 (B 0xd3d0cd8a86605a574b 21 (B 0xca7a6d65635c4d 32 (P 0x66) (P 0x77)) (P 0x8077747168654d)) D))),(B 0x51 60 D (B 0x785a4e 71 (P 0x43) (B 0x4c 21 (P 0x504d) (B 0 9 (B 0xd06259585344 65 (P 0x847a56524d) (B 0x716854524d 42 (P 0x65) (B 0x8a837e 47 (B 0x6c5f 26 (P 0x55) (P 0x74)) (P 0x816c5f)))) (B 0x86716862564f4d44 42 (B 0xad837b7a65 65 (B 0x877f52 14 (P 0x54) (P 0x49)) (P 0x877f52)) D)))))]

theorem checkHp1_p45_5_74 : checkKAll (45) (124) 5 74 (Nat.land 0x582100c840924204224 (rangeMask 5 74)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_5_74 = true := by rfl

def hp0Cert_p45_5 : List (List CertTree) := [hp1Cert_p45_5_9,hp1Cert_p45_5_14,hp1Cert_p45_5_21,hp1Cert_p45_5_26,hp1Cert_p45_5_29,hp1Cert_p45_5_32,hp1Cert_p45_5_35,hp1Cert_p45_5_42,hp1Cert_p45_5_47,hp1Cert_p45_5_51,hp1Cert_p45_5_60,hp1Cert_p45_5_65,hp1Cert_p45_5_71,hp1Cert_p45_5_72,hp1Cert_p45_5_74]

theorem checkHp0_p45_5 : checkHp0Cert (45) 0x582100c840924204224 5 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [9,14,21,26,29,32,35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_5 = true := by
  unfold hp0Cert_p45_5
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_47 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_5_74 ?_
  rfl

def hp1Cert_p45_9_14 : List CertTree :=
[]

theorem checkHp1_p45_9_14 : checkKAll (45) (68) 9 14 (Nat.land 0x582100c840924204224 (rangeMask 9 14)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 14)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_14 = true := by rfl

def hp1Cert_p45_9_26 : List CertTree :=
[(P 0x898683),(P 0x878683)]

theorem checkHp1_p45_9_26 : checkKAll (45) (80) 9 26 (Nat.land 0x582100c840924204224 (rangeMask 9 26)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 26)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 26)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_26 = true := by rfl

def hp1Cert_p45_9_29 : List CertTree :=
[(P 0x88),(P 0x8280787471706e6462)]

theorem checkHp1_p45_9_29 : checkKAll (45) (83) 9 29 (Nat.land 0x582100c840924204224 (rangeMask 9 29)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_29 = true := by rfl

def hp1Cert_p45_9_32 : List CertTree :=
[(P 0x8a888583817d7c7b7776),(P 0x8c8683807f7d7b78777674706e6d6765),(B 0x8483807f7d777674716e 14 (P 0x8d) (P 0x857b))]

theorem checkHp1_p45_9_32 : checkKAll (45) (86) 9 32 (Nat.land 0x582100c840924204224 (rangeMask 9 32)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_32 = true := by rfl

def hp1Cert_p45_9_35 : List CertTree :=
[(P 0x8d),(P 0x85848375746665),(P 0x888685837f69676562),(P 0x8a83807d7b7a746e6c6b6862),(B 0x84807d77746e6b6865 21 (P 0x8966) (B 0x9e958f897e7573 29 (B 0x835e 14 (P 0x85) (P 0x82)) (P 0x88837867)))]

theorem checkHp1_p45_9_35 : checkKAll (45) (89) 9 35 (Nat.land 0x582100c840924204224 (rangeMask 9 35)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_35 = true := by rfl

def hp1Cert_p45_9_42 : List CertTree :=
[(B 0x7b76 32 (P 0x807e7c77) (P 0x8d8c807c)),(P 0x807e),(P 0x958f7c7b76)]

theorem checkHp1_p45_9_42 : checkKAll (45) (96) 9 42 (Nat.land 0x582100c840924204224 (rangeMask 9 42)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_42 = true := by rfl

def hp1Cert_p45_9_47 : List CertTree :=
[(P 0x8c8a817b726c6a686765),(P 0xadaa9d8f8c81a28984838074716e6865625f),(P 0x736c),(B 0xa3a18c84776f6e6866655f 14 (P 0x8d85807b) (B 0xa98d 21 D (P 0x8380))),(B 0x8374716e6865625f 14 (P 0x85827d6c69) (P 0xb6ad9e9b8f8c8982)),(B 0x8a7b7672716e69686765 29 (P 0x7a) (P 0x89817c))]

theorem checkHp1_p45_9_47 : checkKAll (45) (101) 9 47 (Nat.land 0x582100c840924204224 (rangeMask 9 47)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_47 = true := by rfl

def hp1Cert_p45_9_50 : List CertTree :=
[(B 0x736e6c 29 (P 0x8d8a7c) (P 0x8ca49f898381)),(P 0xa3847a7574716e6865),(P 0x7d78),(P 0x6f6e),(B 0x8f8981726e68 26 (P 0x867d76) (P 0x7f7d76)),(B 0x736f6e 32 (P 0x857e7c77) (P 0x9f897c)),(B 0x6e 29 (P 0x8983807a74716d) (B 0x83 32 (P 0x77) (B 0x8c7c 21 (P 0x7a71) (P 0x948d7371))))]

theorem checkHp1_p45_9_50 : checkKAll (45) (104) 9 50 (Nat.land 0x582100c840924204224 (rangeMask 9 50)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_50 = true := by rfl

def hp1Cert_p45_9_51 : List CertTree :=
[(P 0x8d7f7875),(P 0x7f78),(P 0x897574)]

theorem checkHp1_p45_9_51 : checkKAll (45) (105) 9 51 (Nat.land 0x582100c840924204224 (rangeMask 9 51)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_51 = true := by rfl

def hp1Cert_p45_9_60 : List CertTree :=
[]

theorem checkHp1_p45_9_60 : checkKAll (45) (114) 9 60 (Nat.land 0x582100c840924204224 (rangeMask 9 60)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (peelOutside (114) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_60 = true := by rfl

def hp1Cert_p45_9_65 : List CertTree :=
[(B 0xa57c6c6a686765 32 (B 0x8d 21 (P 0x6b) (B 0 26 (P 0x70) (B 0 29 (P 0x8a) (B 0 35 D (B 0 42 (B 0 47 (B 0 50 (P 0x6e) (B 0 51 (P 0x6d) (X 0 LeafCert.inExtraK0))) (P 0x71)) (P 0x7b)))))) (P 0x8d)),(B 0x746b6865625f59565352504f 47 (B 0xc784715e5b4c 29 (P 0x735a) (P 0x8a836a)) (P 0x7cb98a8471)),(P 0x74),(B 0x74716d6b6865625f5e5b59 35 (P 0x7260) (P 0x9a8f7d)),(B 0xbc8c8783807a74716e6b6865625f59565553524f4d 35 (P 0x60) (P 0x64)),(P 0x7a7574),(P 0x69686765)]

theorem checkHp1_p45_9_65 : checkKAll (45) (119) 9 65 (Nat.land 0x582100c840924204224 (rangeMask 9 65)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_65 = true := by rfl

def hp1Cert_p45_9_71 : List CertTree :=
[(B 0xc16c6362615958 60 (P 0x6960) (B 0 32 (P 0x7067) (B 0xc0b1a48d 35 D (P 0x8c74)))),(B 0x746b6a67 32 (P 0x70) (P 0x7c)),(P 0xa28fac837b726b),(P 0x7c7775706e6b),(P 0x716e),(P 0x7574716e6b68),(B 0 42 (P 0x867b7a) (B 0x897a 29 (B 0x87 35 (P 0x73) (P 0x88)) (P 0x9d87))),(P 0x838178726b),(P 0x6f6b6967),(B 0x7462615f5e595856 32 (P 0xaf7cb584756766) (B 0 60 (P 0x8c7c78706a69675a) (B 0 47 (P 0x948c85847567) (B 0xbb8c7c67 21 (P 0x7d766b65) (B 0x716b6a 42 (P 0x76) (P 0x8e7a))))))]

theorem checkHp1_p45_9_71 : checkKAll (45) (125) 9 71 (Nat.land 0x582100c840924204224 (rangeMask 9 71)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 71)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 71)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_71 = true := by rfl

def hp1Cert_p45_9_72 : List CertTree :=
[(B 0x625e5958545351504f4e 47 (P 0xae8c8a7c6abcba7568) (B 0x68 29 (B 0x8a635d5a 50 (P 0x6c60) (B 0x736e 65 (P 0x6c605f56) (P 0x8d7c7a5f))) (P 0x89816e5fc2aca48a8363))),(P 0x7c746a6865),(B 0xa28d867f7b736a62 21 (P 0x6f6c) (P 0x806c)),(P 0xa28fad83736c6a),(P 0x726f6e6d6a686665635e),(P 0x6b6a6968656362),(P 0x706e6765),(P 0x817c7573716e6c6a68656362),(P 0x817b78736e6c6a),(P 0x73),(P 0x706a6865),(P 0x8f7c746a6865636260),(B 0x626159585351 32 (P 0x6fbc84757466) (B 0 42 (P 0x8d8c86736e6c5f5e5d) (B 0 14 (B 0x7b5e5d54 29 (P 0x7f73726e6c63) (B 0x7c63 35 (P 0x8d8974) (B 0x74 60 (P 0x6960) (P 0x8d8c)))) (B 0x7b5e5d54 65 (P 0x8f7c746a635f56) (B 0x7cbcab8d6b5f 35 (P 0x7d7372) (P 0x877372))))))]

theorem checkHp1_p45_9_72 : checkKAll (45) (126) 9 72 (Nat.land 0x582100c840924204224 (rangeMask 9 72)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (peelOutside (126) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_72 = true := by rfl

def hp1Cert_p45_9_74 : List CertTree :=
[(B 0x6362595854534f4c 60 (P 0x726e6c6857) (P 0xa48a6c)),(B 0x77746e68625f5e59585653504f4d4c49 47 (P 0x7d756a6155) (B 0x7d 42 (P 0x89837b6a5a) (B 0x835b 26 (P 0x734b) (B 0 50 (B 0x63 32 (P 0x87) (P 0x8c8b)) (P 0x807a6f6a52))))),(P 0x706e68676261),(P 0x7c6b6968676261),(P 0x9a8b837d75746d68676261),(P 0x77746e6d6863625f5e5c59585653),(P 0x706e68676261),(P 0x605d59585653),(B 0x62595856534f 26 (P 0x6f6d6b68605f5e55) (B 0x8661 21 (P 0x74716b6a68) (B 0x6750 35 (B 0x746b 50 (P 0x76716d685c) (P 0x7773)) (P 0xa8a38c7a746b5e)))),(P 0x9e8d8a8683807d7774716e6865625f595653504d4c47444140),(B 0xd0625853514e 26 (P 0x57) (B 0xc686 65 (P 0x6c564d) (B 0x68544d 21 (P 0x6c) (B 0x747150 47 (P 0x6c6a5f) (B 0x7d6a5f 14 (P 0x8a8381806349) (B 0x8049 35 (P 0x6b60) (B 0x60 32 (P 0x87855d) (P 0x837e725d))))))))]

theorem checkHp1_p45_9_74 : checkKAll (45) (128) 9 74 (Nat.land 0x582100c840924204224 (rangeMask 9 74)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 74)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 74)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_9_74 = true := by rfl

def hp0Cert_p45_9 : List (List CertTree) := [hp1Cert_p45_9_14,hp1Cert_p45_9_26,hp1Cert_p45_9_29,hp1Cert_p45_9_32,hp1Cert_p45_9_35,hp1Cert_p45_9_42,hp1Cert_p45_9_47,hp1Cert_p45_9_50,hp1Cert_p45_9_51,hp1Cert_p45_9_60,hp1Cert_p45_9_65,hp1Cert_p45_9_71,hp1Cert_p45_9_72,hp1Cert_p45_9_74]

theorem checkHp0_p45_9 : checkHp0Cert (45) 0x582100c840924204224 9 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [14,21,26,29,32,35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_9 = true := by
  unfold hp0Cert_p45_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_14 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_9_74 ?_
  rfl

def hp1Cert_p45_14_42 : List CertTree :=
[(P 0x857a74),(B 0xbb8680706f6c 21 D (P 0x85)),(P 0x807766),(B 0x9e8f8c897d74 32 (P 0x76) (B 0x7e 29 D (B 0x7b 26 (P 0x78) (K 0))))]

theorem checkHp1_p45_14_42 : checkKAll (45) (101) 14 42 (Nat.land 0x582100c840924204224 (rangeMask 14 42)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 42)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_42 = true := by rfl

def hp1Cert_p45_14_47 : List CertTree :=
[(B 0x8c83807d72716f6d 32 D (P 0x8d))]

theorem checkHp1_p45_14_47 : checkKAll (45) (106) 14 47 (Nat.land 0x582100c840924204224 (rangeMask 14 47)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 47)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_47 = true := by rfl

def hp1Cert_p45_14_50 : List CertTree :=
[(P 0x84817a71),(B 0x86807d7a726f6e6d 32 (P 0x7e76) (B 0x76 29 D (B 0x7b 35 D (B 0x73 26 (P 0x70) (K 0))))),(B 0x6d4f 42 (B 0x9f837db5ae8e726f6c 32 D (P 0x85)) D)]

theorem checkHp1_p45_14_50 : checkKAll (45) (109) 14 50 (Nat.land 0x582100c840924204224 (rangeMask 14 50)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 50)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_50 = true := by rfl

def hp1Cert_p45_14_51 : List CertTree :=
[(P 0x716d6b),(B 0xb289 32 (P 0xa9a1847775) (B 0x857675 29 (P 0x7f) (B 0x7b72 26 (P 0x7e6f) (B 0x7f 35 (K 0x7873) (K 0x7873))))),(B 0x6d6968 32 D (P 0x8480)),(B 0x6d696665 21 (P 0x6b6a) (B 0x897d6e6a 42 (B 0x806c 29 D (B 0x72 35 D (B 0x8f 32 (P 0x8875) (B 0x75 47 (P 0x7667) (B 0x67 26 (P 0x6f) (K 0)))))) D))]

theorem checkHp1_p45_14_51 : checkKAll (45) (110) 14 51 (Nat.land 0x582100c840924204224 (rangeMask 14 51)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_51 = true := by rfl

def hp1Cert_p45_14_60 : List CertTree :=
[(B 0x9d847a74706b4d 35 (P 0x81) (P 0x8c)),(B 0x7870 42 (P 0x817f7e7b72) (B 0xac8a867b 29 (P 0x817f6c) (P 0x978e6c))),(B 0x8a8664635e5d575552 32 (P 0x7e7b6a6966) (P 0x9c9a938d8b84)),(P 0x7b),(B 0x877673726c696764635e5d5a585755 32 (P 0x665b) (P 0x8281706f6d6a5b)),(P 0x7b),(P 0x8b858382807371706d),(B 0x6e5d5a5752 32 (P 0x807dbc8477756c6966) (P 0x8a8984807d7a77)),(B 0x665d57 50 (P 0x6e5c5249) (B 0x635249 29 (P 0x8c8a827bada18e898481756f6c5e4e) (B 0x7a695e4e 47 (P 0x716f4c) (B 0x9d8d8987847b726760 35 (P 0x54) (B 0x7358 26 (P 0x4b) (B 0x8e856a 42 (P 0x6c5a) (P 0x766d5a)))))))]

theorem checkHp1_p45_14_60 : checkKAll (45) (119) 14 60 (Nat.land 0x582100c840924204224 (rangeMask 14 60)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_60 = true := by rfl

def hp1Cert_p45_14_65 : List CertTree :=
[(B 0xb1aeab846c6b63 42 (P 0x9c867b) D),(B 0x6b5f564d 42 (P 0x6f6e6c605954) D),(B 0x716e6c6b64635f5d 35 (P 0x85827673725e) (P 0x8b85827a76735e)),(B 0x8d7a706e6b635f5d 42 (P 0x716d6c60) D),(B 0x6e6b5f5d5655 42 (P 0x7372716f6d6c605954) D),(B 0x8172716f6e6d595655 32 (P 0x7e) (B 0x7e 29 D (K 0x7b))),(B 0x8d8c856e6b635f5d 42 (P 0x6c60) D),(B 0x716e6c6b64635f5d 42 (P 0x6f60) D),(B 0x7a6e6d66625f585756554d 42 (B 0x86716c 29 D (B 0x72 50 D (B 0x64 32 (P 0x978b75) (B 0x75 35 D (B 0x6a 47 (P 0x8467) (K 0x67)))))) D),(B 0x635e 21 (B 0x846b5f 26 (P 0x73716f6e) (P 0x8a9d9987736964)) (P 0x998a87847a716e6b5f))]

theorem checkHp1_p45_14_65 : checkKAll (45) (124) 14 65 (Nat.land 0x582100c840924204224 (rangeMask 14 65)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 65)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 65)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_65 = true := by rfl

def hp1Cert_p45_14_71 : List CertTree :=
[(B 0x6c6b6a6867 42 (B 0x7b 50 D (P 0x807a)) (P 0x817b)),(B 0x8d746c6b6865635d585450 42 (P 0x7159) D),(B 0x8374706b68655d585450 42 (P 0x5a59) D),(P 0x8b88827d7c73726c6b6867656463615d5854),(P 0x5a),(P 0x8e8d8b857c726d6c6b68676564635d),(P 0x7674736e6c6b6867656463615d5854),(P 0x74),(B 0x6856544b4947 51 (P 0x7874726c6a6751) (B 0x63 60 (P 0x6f6c696748) (B 0x5d 42 (P 0x8e86817b726c6a675a59) D)))]

theorem checkHp1_p45_14_71 : checkKAll (45) (130) 14 71 (Nat.land 0x582100c840924204224 (rangeMask 14 71)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_71 = true := by rfl

def hp1Cert_p45_14_72 : List CertTree :=
[(B 0xb5716e6d6b67 42 (P 0x7b73) (B 0x7b 29 (P 0x6c) (P 0x8f))),(B 0 42 (P 0x9f9d9c8f8d8a867b74706f) D),(B 0x5e5d5a 26 (P 0xa18d8a7b6f6c6160) (B 0x7e7b6c60 42 (P 0x7f70676462) D)),(B 0x66635e 47 (P 0x7e7b72c2b8b0848378756c) (B 0 21 (P 0xbbb5716b) (B 0 42 (P 0xb5b2a4867467625d) (B 0x8c7b67 26 (P 0x86847572706f605d) D)))),(B 0x786d63 21 (P 0x8272706b6a) (B 0x6a 47 (P 0x827c) (P 0x8270bba3a28c))),(P 0xb68f86adab8e898381807b),(P 0x756c),(P 0xa48178),(B 0xa38d78756d63 21 D (P 0x82)),(B 0 29 (B 0x8a866c 42 D (B 0x7b70 47 D (B 0x8e8d7f7e6d 32 (P 0x66) (P 0xbc6f)))) (P 0x817e7b78726fb8b68a706c63)),(B 0xb57a716e6d6b67 42 (P 0x7b) (P 0x8f7b)),(B 0x7468615e5d5958 32 (P 0x6f6abc7566) (B 0x67 60 (P 0x6f696360) (B 0xbc8d 42 (P 0x9c8f867b65) D)))]

theorem checkHp1_p45_14_72 : checkKAll (45) (131) 14 72 (Nat.land 0x582100c840924204224 (rangeMask 14 72)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 72)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_72 = true := by rfl

def hp1Cert_p45_14_74 : List CertTree :=
[(B 0x776d68 42 (B 0x7a 32 (B 0 26 (P 0x6a) (B 0 35 (B 0 47 D (B 0 50 (P 0x76) (B 0 51 (P 0x75) (B 0 60 (P 0x6c) (B 0 65 D (X 0 LeafCert.inExtraK0)))))) (P 0x85))) (P 0x70)) (P 0x7e7a)),(B 0x7768625e5d56544f4d 51 (P 0x57) (B 0x6563 47 (P 0xaf8e7f726d5b) (B 0x615b 35 (P 0x7c726d55) (B 0x8e8b7f73716755 50 (P 0x58) (P 0x8882))))),(B 0x846c6863625d5654 42 (P 0x7a69655c) D),(B 0x706c686763625d56 42 (P 0x69655c) D),(P 0x696867),(P 0x7671706d6c6a6867646362615e5d),(P 0x7c767371706d6c686763625e5d),(P 0x77716d),(B 0x68625d56544f4d4b 60 (P 0x77716d6c574e) (B 0x77 42 (B 0xad817b747165635c 26 (P 0x6a) (P 0x7a6d55)) D)),(B 0x686256544f4d 60 (P 0x6f6c646357) (B 0x775d 42 (P 0x7e7b726c) D)),(B 0x8663625856544f4e4d 71 (P 0x4c) (B 0x68 26 D (B 0x7155 50 (P 0x61) (B 0x817861 21 (P 0x50) (B 0 47 (P 0x6a) (B 0 60 D (B 0 42 (B 0xad837b7a65 32 D (P 0x8773)) D)))))))]

theorem checkHp1_p45_14_74 : checkKAll (45) (133) 14 74 (Nat.land 0x582100c840924204224 (rangeMask 14 74)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (peelOutside (133) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_14_74 = true := by rfl

def hp0Cert_p45_14 : List (List CertTree) := [hp1Cert_p45_14_42,hp1Cert_p45_14_47,hp1Cert_p45_14_50,hp1Cert_p45_14_51,hp1Cert_p45_14_60,hp1Cert_p45_14_65,hp1Cert_p45_14_71,hp1Cert_p45_14_72,hp1Cert_p45_14_74]

theorem checkHp0_p45_14 : checkHp0Cert (45) 0x582100c840924204224 14 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [21,26,29,32,35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_14 = true := by
  unfold hp0Cert_p45_14
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_14_74 ?_
  rfl

def hp1Cert_p45_21_42 : List CertTree :=
[]

theorem checkHp1_p45_21_42 : checkKAll (45) (108) 21 42 (Nat.land 0x582100c840924204224 (rangeMask 21 42)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (peelOutside (108) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 42)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_42 = true := by rfl

def hp1Cert_p45_21_47 : List CertTree :=
[(P 0x96938f8b83),(P 0xb68f8c8983807d7a747372716e6a68),(P 0x7b7a)]

theorem checkHp1_p45_21_47 : checkKAll (45) (113) 21 47 (Nat.land 0x582100c840924204224 (rangeMask 21 47)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 47)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 47)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_47 = true := by rfl

def hp1Cert_p45_21_50 : List CertTree :=
[(B 0xa9a29f878678716f6e6b 42 (P 0x72) D),(B 0x8e8c81807d74 29 (P 0x887b7a76) D),(P 0x7e7b7a),(B 0x847a74716e6b68655b58 35 (P 0xa7a19e8d878280a28e8c8961) (B 0x87ac9f9c8e817d61 32 (P 0x8c64) (P 0x8b7e7876)))]

theorem checkHp1_p45_21_50 : checkKAll (45) (116) 21 50 (Nat.land 0x582100c840924204224 (rangeMask 21 50)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 50)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 50)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_50 = true := by rfl

def hp1Cert_p45_21_51 : List CertTree :=
[(P 0xa28b8681787573716e6b6a),(B 0x6e6b66 42 D D)]

theorem checkHp1_p45_21_51 : checkKAll (45) (117) 21 51 (Nat.land 0x582100c840924204224 (rangeMask 21 51)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_51 = true := by rfl

def hp1Cert_p45_21_60 : List CertTree :=
[(B 0x6b 29 (P 0xa4867a706c6a63) (B 0x6c 47 (B 0xa789877a71706a68 32 (P 0x7e6f) (P 0x8d7e)) (P 0xa296938d8a80b1a98671))),(B 0x8aa7897b7a747370 50 (P 0x816e) (P 0x836e)),(P 0x8987827a78747370),(P 0x84817a7876747372716f6e6c6a),(P 0x7e7a787473),(B 0x8784786e6c6b6a 35 (P 0x74737269) (B 0xa9817369 32 (P 0x66) (P 0x8c7e)))]

theorem checkHp1_p45_21_60 : checkKAll (45) (126) 21 60 (Nat.land 0x582100c840924204224 (rangeMask 21 60)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (peelOutside (126) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_60 = true := by rfl

def hp1Cert_p45_21_65 : List CertTree :=
[(B 0xa78987706f6b6965 42 (P 0x8374) D),(B 0x6b 42 (P 0x8a837e7b7472) (B 0x7b74 47 (B 0x80 26 (P 0x78) D) (P 0x9f8371))),(B 0x756b 50 D (P 0x9f8c736e)),(P 0x8983807e7472716e6b6a5d5c),(P 0xb59f8d89847e7d7574716e6c6b655f5c),(B 0x7a6b65615f56 35 (P 0x8f8e8274bbb18c7d75726a66) (P 0x7873b1aeab9f8f817d7c63)),(B 0x706b6965 32 (P 0x898784b56f) (P 0x8a998784786f6a))]

theorem checkHp1_p45_21_65 : checkKAll (45) (131) 21 65 (Nat.land 0x582100c840924204224 (rangeMask 21 65)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 65)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 65)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_65 = true := by rfl

def hp1Cert_p45_21_71 : List CertTree :=
[(B 0x7b6e 35 (P 0x8073) (B 0x73 42 (B 0x8a 47 (P 0x7d) (B 0 32 (P 0x85) (B 0 50 (P 0x7a) (B 0 51 D (B 0 60 (P 0x70) (X 0 LeafCert.inExtraK0)))))) (P 0x8f8a))),(P 0x66615f5c),(P 0x898174716b61605f),(P 0x8a82716e6d6b67),(P 0xb5a5a09f8d84837c716e6c6b),(B 0x8880a5a28782716e6d6b67 32 (P 0x70) D),(B 0x716e6b66 32 D (P 0x8c897c7873)),(P 0x77716f6b615f5c),(B 0x716e 29 (P 0x8f7b6d6c6b) (B 0x6d 35 (P 0x8173726b) (B 0x73 51 (P 0x7f786b) (B 0x89 50 (B 0x8e 42 (P 0x80) (P 0x7a)) (P 0x9d8e)))))]

theorem checkHp1_p45_21_71 : checkKAll (45) (137) 21 71 (Nat.land 0x582100c840924204224 (rangeMask 21 71)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 71)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 71)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_71 = true := by rfl

def hp1Cert_p45_21_72 : List CertTree :=
[(B 0x746e 42 (P 0x7a) (P 0x8f8a)),(P 0x897874),(B 0x7b74716e 42 D (B 0x80 29 (P 0x6c) (P 0x8f))),(B 0x7b6e6a67 65 (P 0x8771) (B 0x6b 32 (P 0x756f) (B 0 42 (P 0x817a6c) (B 0 60 (P 0x7670) D))))]

theorem checkHp1_p45_21_72 : checkKAll (45) (138) 21 72 (Nat.land 0x582100c840924204224 (rangeMask 21 72)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (peelOutside (138) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 72)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_72 = true := by rfl

def hp1Cert_p45_21_74 : List CertTree :=
[(B 0x615e5c57 65 (B 0x776f6e6b 47 (P 0x7f) (P 0x80)) (B 0xb0866e5f56 42 (B 0x7a77b4ad8a7b62 32 (B 0 35 (P 0x8e) (B 0 47 (B 0 50 (P 0x7d) (B 0 51 (P 0x7c) (B 0 60 (P 0x73) (X 0 LeafCert.inExtraK0)))) (P 0x7f))) (P 0x70)) (P 0xa28a877a62))),(B 0x777574 42 (B 0 47 (P 0x7f) (B 0 50 (P 0x7d) (B 0 35 (P 0x88) (B 0 51 (P 0x7c) (B 0 60 (P 0x73) (X 0 LeafCert.inExtraK0)))))) (P 0x7a)),(B 0x8f8c86787774706e69615f5e5c 42 (P 0x6d62) D),(P 0xb2ad8a7b776e),(B 0xb59f877d77706f6e6b 35 (P 0x827473) D),(P 0x867c77706e6b69),(P 0x8fa18c86777674736e69615f5e5c),(P 0x8e98898677746e6b68656462615f5e5c),(B 0x86615f5c595552 65 (P 0x716e6d6b6a676562) (B 0 47 (B 0x8b776e6d6b6a67 42 (P 0x7a) (P 0x85)) (B 0x68 32 (B 0x77706d6b6a646258 51 (P 0x7c) (P 0x7f)) (B 0 51 (P 0x7c777572706e64) (B 0xa0836e6b64 60 (P 0x76) (B 0xaf8d77 42 (B 0x8a857b62 50 (P 0x65) (P 0x6d)) D)))))),(P 0x51)]

theorem checkHp1_p45_21_74 : checkKAll (45) (140) 21 74 (Nat.land 0x582100c840924204224 (rangeMask 21 74)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 74)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 74)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_21_74 = true := by rfl

def hp0Cert_p45_21 : List (List CertTree) := [hp1Cert_p45_21_42,hp1Cert_p45_21_47,hp1Cert_p45_21_50,hp1Cert_p45_21_51,hp1Cert_p45_21_60,hp1Cert_p45_21_65,hp1Cert_p45_21_71,hp1Cert_p45_21_72,hp1Cert_p45_21_74]

theorem checkHp0_p45_21 : checkHp0Cert (45) 0x582100c840924204224 21 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [26,29,32,35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_21 = true := by
  unfold hp0Cert_p45_21
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_21_74 ?_
  rfl

def hp1Cert_p45_26_42 : List CertTree :=
[(B 0x837f7b73 32 (P 0x8482) (P 0x8b827c)),(P 0x6e6c),(P 0x88878682817f7e7d7b78)]

theorem checkHp1_p45_26_42 : checkKAll (45) (113) 26 42 (Nat.land 0x582100c840924204224 (rangeMask 26 42)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_42 = true := by rfl

def hp1Cert_p45_26_47 : List CertTree :=
[(B 0xa2866968635f57 42 (P 0x7a6f5a51) D),(P 0x7a71)]

theorem checkHp1_p45_26_47 : checkKAll (45) (118) 26 47 (Nat.land 0x582100c840924204224 (rangeMask 26 47)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_47 = true := by rfl

def hp1Cert_p45_26_50 : List CertTree :=
[(B 0xa28671696357 42 (P 0x7b7a785d5a51) D),(B 0x878478776f6e696657 42 (P 0x726c5a54) D),(P 0x8680),(B 0x7d6e685f57 42 (P 0x7b7a785d5a51) D)]

theorem checkHp1_p45_26_50 : checkKAll (45) (121) 26 50 (Nat.land 0x582100c840924204224 (rangeMask 26 50)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_50 = true := by rfl

def hp1Cert_p45_26_51 : List CertTree :=
[(P 0xa38f8d87847775706f5e575552),(P 0x85747372706f5d5b5755),(P 0x807f71705f),(B 0x8969666357 42 (B 0x866f625c 47 (P 0x5f) (P 0x6c)) D)]

theorem checkHp1_p45_26_51 : checkKAll (45) (122) 26 51 (Nat.land 0x582100c840924204224 (rangeMask 26 51)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_51 = true := by rfl

def hp1Cert_p45_26_60 : List CertTree :=
[(B 0x866c6152 32 (B 0x7769636051 47 (P 0x83817e7b78765f) (B 0x8daf847167 42 (P 0x827e7b78) (B 0x7e7b 51 (B 0x7c75 35 (P 0x72) (P 0x8b8578)) (P 0x8e8c8b877875)))) (B 0x77 50 (P 0x918faca089807d7a78706f5c55) (B 0x6355 47 (P 0x807e7d7b787658) (B 0xa48b6a 42 (B 0xb0af8d8a85807e72605d5b 35 D (P 0x6d67)) (P 0x8c8a87817e7876726f69605d5b))))),(B 0xb084756c 42 (P 0x8c8a7e7c7874) (B 0xaf8c8a 50 (P 0x7f6e) (B 0x80 47 (B 0x9a8d8b837c 51 (P 0x81) (P 0x78)) (B 0x857f7e7c76 35 (P 0x88) (P 0x8e))))),(B 0x7e6b6961605d 42 (P 0x86817f) (P 0x8e817f)),(B 0x8eb0ad9e8a858382807e7b736c6a6261605d 35 (P 0x66) (P 0x6d64)),(B 0xa78c8b858483807d 35 (P 0x88) (P 0x7f)),(B 0x6f6e6c635c5a 35 (P 0x7c78) (P 0x8c898781)),(B 0x7e6b6961605d 42 (P 0x86817f) (P 0x85817f))]

theorem checkHp1_p45_26_60 : checkKAll (45) (131) 26 60 (Nat.land 0x582100c840924204224 (rangeMask 26 60)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_60 = true := by rfl

def hp1Cert_p45_26_65 : List CertTree :=
[(B 0x635f5a564d 42 (P 0x74716e6b59) (B 0x7b71 60 (P 0x867a6e6b694e) D)),(B 0x71706f6b61605f 42 (P 0x847e7a76746e65) D),(P 0x9a8e807e76),(P 0x7e),(P 0x7c7a786d6b69615f),(P 0x807e625f),(B 0x716e6b 42 (B 0x8a86807a 32 (P 0x7570) (P 0x7e70)) (P 0x8c8a86807a))]

theorem checkHp1_p45_26_65 : checkKAll (45) (136) 26 65 (Nat.land 0x582100c840924204224 (rangeMask 26 65)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_65 = true := by rfl

def hp1Cert_p45_26_72 : List CertTree :=
[(B 0x64 65 (P 0xb5ad8f7a716e6d6b) (B 0x67 32 (P 0xb58a87817e726f6c6966) (B 0x6a 42 (P 0x94918f8a83807a7472) (B 0 60 (P 0x8eb38b7f73b28a86706f) D)))),(P 0x87817e7b726f6c),(B 0xac7c7b726f6d6a 42 (P 0x7a) (P 0x9a8f8e)),(P 0x7e7b7a747372),(B 0x8d867b73726f 47 D (P 0x85)),(P 0x6e6b6a)]

theorem checkHp1_p45_26_72 : checkKAll (45) (143) 26 72 (Nat.land 0x582100c840924204224 (rangeMask 26 72)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_72 = true := by rfl

def hp1Cert_p45_26_74 : List CertTree :=
[(B 0x686662585756 60 (P 0x787776715a) (B 0x9b86776f 42 (P 0x7a765c) D)),(B 0x70696862605e5b5756 60 (P 0x8e807e77736f5a) (B 0x87776f 42 (P 0x7a715c) D)),(P 0x7e777271706f686564),(P 0x9f8d7e77746f68656461),(B 0x897e70696862605e5b5756 47 (P 0x7c77767367) (B 0xb58e888061 60 (P 0x5a) (B 0x8a73 42 (P 0x5c) D)))]

theorem checkHp1_p45_26_74 : checkKAll (45) (145) 26 74 (Nat.land 0x582100c840924204224 (rangeMask 26 74)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 74)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_26_74 = true := by rfl

def hp0Cert_p45_26 : List (List CertTree) := [hp1Cert_p45_26_42,hp1Cert_p45_26_47,hp1Cert_p45_26_50,hp1Cert_p45_26_51,hp1Cert_p45_26_60,hp1Cert_p45_26_65,hp1Cert_p45_26_72,hp1Cert_p45_26_74]

theorem checkHp0_p45_26 : checkHp0Cert (45) 0x582100c840924204224 26 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [29,32,35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_26 = true := by
  unfold hp0Cert_p45_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_65 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_26_74 ?_
  rfl

def hp1Cert_p45_29_42 : List CertTree :=
[(B 0xb5b2ab8d8a847e7c7b777675737271706e6963 35 (P 0x8e8c8981) (P 0x8b888281)),(K 0x8f8e8a8987857d61)]

theorem checkHp1_p45_29_42 : checkKAll (45) (116) 29 42 (Nat.land 0x582100c840924204224 (rangeMask 29 42)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 42)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_42 = true := by rfl

def hp1Cert_p45_29_47 : List CertTree :=
[(B 0x8d84837e756f6c68635f 35 (P 0xbbb8b5a99d9a95948e7f7d7c706d615e52) (P 0xb5b2a9a3978f8e8b827f7d7370675e5552)),(P 0x8a898583807d7a76625f5d)]

theorem checkHp1_p45_29_47 : checkKAll (45) (121) 29 47 (Nat.land 0x582100c840924204224 (rangeMask 29 47)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 47)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_47 = true := by rfl

def hp1Cert_p45_29_50 : List CertTree :=
[(B 0xa38d8c8b847f7d7775716f6e6c63 42 (P 0x807b5d54) D),(B 0x878178726e63615c 32 (P 0x887673706d6c6a65645e) (P 0x8e8b8885807d7c7364605e5b5855)),(B 0x8a8281807d7c 32 (P 0x7e) (K 0x7e)),(B 0x64c7b2a08d8b847e7d6e6c68635f 42 (P 0x7b7a54) D)]

theorem checkHp1_p45_29_50 : checkKAll (45) (124) 29 50 (Nat.land 0x582100c840924204224 (rangeMask 29 50)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 50)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_50 = true := by rfl

def hp1Cert_p45_29_51 : List CertTree :=
[(B 0x77757372706c69 47 (P 0x80) (B 0x8f8d87847c 35 (P 0x8278) (P 0x858178))),(B 0x9d8c877c 42 (K 0x817f7b) D),(K 0x8a8582817f7c7a7871),(P 0x8480),(B 0x7d 35 (P 0x89) (B 0x8782817c 42 (B 0x7f7b 32 (P 0x8875) (B 0x75 47 (P 0x8476) (K 0x76))) D))]

theorem checkHp1_p45_29_51 : checkKAll (45) (125) 29 51 (Nat.land 0x582100c840924204224 (rangeMask 29 51)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 51)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_51 = true := by rfl

def hp1Cert_p45_29_60 : List CertTree :=
[(B 0xac867b706f6c69 42 (P 0x8a84817e78) (B 0xa08f8a 47 D (B 0x8b7e7c 35 (P 0x8572) (P 0x8e72)))),(B 0x7c7b7873 47 (P 0x82817e) (P 0x8584)),(P 0x8c83807f7e7c7b7876737271706f6d6c69676463605d),(P 0x686463605d),(P 0x81807f7d7c7b7877736c696764635d),(B 0x8c8a817e7c7877756f6c675d 50 (P 0x7d58) (B 0x73 47 (B 0x8e8d8468 42 (P 0x8372716960) (P 0x715b)) (B 0xa08e8584 42 (P 0x716d6964605b) (P 0x726d69605b))))]

theorem checkHp1_p45_29_60 : checkKAll (45) (134) 29 60 (Nat.land 0x582100c840924204224 (rangeMask 29 60)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 60)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_60 = true := by rfl

def hp1Cert_p45_29_65 : List CertTree :=
[(B 0x706e6b 60 (P 0x867b7a73716c69) (B 0x6c 42 (B 0xa38b8a7b7471 47 D (P 0x8d84)) D)),(B 0x6e6d6c6b 50 (P 0x8b87827b76737271) (B 0x8f87828073 42 (P 0x747271) D)),(B 0x8a7c7b74 47 (P 0x8376) (B 0x76 50 D (B 0x73 51 (K 0x7a72) (K 0x7a72)))),(P 0x867b716e)]

theorem checkHp1_p45_29_65 : checkKAll (45) (139) 29 65 (Nat.land 0x582100c840924204224 (rangeMask 29 65)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (peelOutside (139) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 65)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_65 = true := by rfl

def hp1Cert_p45_29_71 : List CertTree :=
[(B 0x84756c6863615a59 42 (P 0x71706b62) (B 0x8a7b7065 60 (P 0x6f60) D)),(P 0x8e7b7674706865635a5855),(B 0x8a7e7b746865635a 51 (P 0x60) (P 0x696762)),(B 0x68635f5a5855 42 (P 0x7b7a767459) (P 0x8e7a76747065))]

theorem checkHp1_p45_29_71 : checkKAll (45) (145) 29 71 (Nat.land 0x582100c840924204224 (rangeMask 29 71)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 71)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_71 = true := by rfl

def hp1Cert_p45_29_72 : List CertTree :=
[(P 0x8d8a8784817875726f6c),(B 0x6c6963605e5d5a58 47 (P 0x8584a97d7c6d61) (B 0x67 60 (P 0x8bb1a7a386847e7670) (B 0xada38c78766d5b 42 (P 0x8273) D))),(P 0xa386787772706f6c67),(P 0x8f7c7a76716e6d6c6b),(B 0x6c6b6865 32 (P 0x75746f66) (B 0x746d67 60 (P 0x8d8c766f) (B 0xa98d 42 (P 0x7f) D)))]

theorem checkHp1_p45_29_72 : checkKAll (45) (146) 29 72 (Nat.land 0x582100c840924204224 (rangeMask 29 72)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 72)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 72)) (45))))) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) hp1Cert_p45_29_72 = true := by rfl

def hp0Cert_p45_29 : List (List CertTree) := [hp1Cert_p45_29_42,hp1Cert_p45_29_47,hp1Cert_p45_29_50,hp1Cert_p45_29_51,hp1Cert_p45_29_60,hp1Cert_p45_29_65,hp1Cert_p45_29_71,hp1Cert_p45_29_72]

theorem checkHp0_p45_29 : checkHp0Cert (45) 0x582100c840924204224 29 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [32,35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_29 = true := by
  unfold hp0Cert_p45_29
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p45_29_72 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  rfl

def hp0Cert_p45_32 : List (List CertTree) :=
[[(P 0x8c8b8a84826b6a696766645e5d5b5a58)],[(B 0x827671c4bbb3a08e8b888483807e7d7c7573706f6a68665f5e5855 42 (P 0x54) D),(P 0x62605f)],[(P 0x67666561605e5b58),(B 0x8482807f 35 D (P 0x8d85)),(P 0x9a8e8b88848382817f7e7d7c7a7573706f6e6d6a686664615f5b)],[(B 0x8782615e57 42 (P 0x9a8f8e8886817e) D),(P 0x8d89888685848165),(B 0x77756f6357 42 (B 0x89a08a807e7d7c5a 35 D (P 0x8887)) D)],[(B 0x8784817e787675 47 (P 0x807f) (P 0x897f)),(P 0x8785837f7d),(B 0xa087847d78777573706f6c696760 47 (P 0x8b857c68) (B 0x8d8b7e7c 42 (B 0x76 50 (P 0x6d) (P 0x65)) (P 0x8076)))],[(B 0xb5706d6b665f5d5b56 60 (P 0x6c57) (B 0x6f6e 42 (P 0x85827e73715c) D)),(B 0x7e7c7473 47 D (B 0x84 50 D (P 0x8076))),(P 0x8b8784807a7675737170)],[(B 0x7eac9e9d8a867b74706a6866655d5b 47 (P 0x5e) (P 0x9f88837a67)),(B 0x68665f5d5b 42 (P 0x59) (B 0x8074717065 60 (P 0x5a) D))],[(B 0xb56d66635e5d55 42 (P 0xadaaa78f8a867b) (B 0x7b 60 (P 0x8478757372706f6c) D)),(P 0x867b7a7574716a),(P 0x84817b787775747372706f6c6663605d),(P 0x6b6a66)],[(B 0x706f68666261 60 (P 0x69) (B 0x8c847877 42 (P 0x65) D)),(P 0x7b757471706766),(B 0x706766625d 35 D (B 0x7f7571685e 47 (B 0xa38b86807e7661 50 D (P 0x6a)) (P 0x9a8f8b7e766f61))),(B 0x706b68666261 51 (P 0x6e) (B 0x898475 50 D (P 0x827f7a736d))),(B 0x666362 42 (P 0x7b65) (B 0x80716865 60 D D))]]

theorem checkHp0_p45_32 : checkHp0Cert (45) 0x582100c840924204224 32 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [35,42,47,50,51,60,65,71,72,74] hp0Cert_p45_32 = true := by rfl

def hp0Cert_p45_35 : List (List CertTree) :=
[[],[(P 0x8d888785838262)],[(P 0x7b5d),(P 0xafac9d8e8b87858381807f7d7c787675726e6d6864615f5e5b58)],[(K 0x8e8a88878683825d),(P 0x8482806866),(B 0x8380bba3877d787572706f6e6b6a6665635e57 42 (P 0x8a88) D)],[(P 0x8a867b),(P 0x805f),(P 0x988c8981807e7d7c),(B 0x8883817e6b69625d 47 (P 0x8b84) (P 0x8584))],[(B 0x9e9d9a8a8673 50 D (P 0x80)),(B 0x807c 42 (P 0x8a867a) (P 0x897a))],[(B 0xb6ac7b746865605b 60 (B 0x837f7e7a785d 47 D (B 0 50 (P 0x7c) (B 0 51 (P 0x7d) (X 0 LeafCert.inExtraK0)))) (P 0x9e8a867a786f6b64)),(P 0x837f7e7a77746b),(B 0x6b68 51 (P 0x7d6e) (B 0x72 50 (B 0x8b878280 47 D (P 0x85)) (P 0x889a8e8b879d8f8d8980736d)))],[(P 0x837e7b7a72716d6a69),(P 0x6e6d6a69),(P 0x897c7b7874)],[(P 0x8780a87eb6afab7b716865),(P 0x858077),(P 0x807471706d6c),(B 0x8077 47 (P 0x9a8876) (P 0x888576)),(B 0x686160 42 (P 0x878077bab6b4afab7b62) (B 0x71706562 60 (P 0x807877746c69) D)),(B 0x72696362 51 (P 0x7570) (B 0x8f8d70 71 (P 0x61) (B 0x7168 42 (P 0x8c837a65) (P 0x838065))))]]

theorem checkHp0_p45_35 : checkHp0Cert (45) 0x582100c840924204224 35 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [42,47,50,51,60,65,71,72,74] hp0Cert_p45_35 = true := by rfl

def hp0Cert_p45_42 : List (List CertTree) :=
[[],[(P 0x858483827f6c)],[(P 0x84),(B 0xb3b28f878681807f7c7a76757473726f6e69666362 47 (P 0x8483) (K 0x898883))],[(P 0x8c86856862),(P 0x8b8a87868584807f7e7a)],[(B 0x86858480 51 (B 0x83 50 (P 0x82) (X 0 LeafCert.inExtraK0)) (P 0x8c83)),(P 0x8886),(B 0x82807271706e6a6765 47 (P 0x8c8988858483) (K 0x8e8d888583)),(P 0x8c8a86858480)],[(B 0x847b75746c686765 50 (P 0x8b82) (P 0x8882)),(P 0x958f8d8b89807e7c74736a686765),(B 0x81807d7c7a73716d686765 60 (P 0x6f6b) (P 0x64)),(P 0x8380777473716f6d6b6865),(B 0x747371 60 (P 0x8b8a8685807670) (B 0xa38b868570 50 (P 0x8f) (P 0x82)))],[(B 0x807b757271 50 (P 0x6f) (P 0x8a9c8e8782))],[(B 0x767571706c68 60 (B 0x8584807c7877 50 D (B 0 51 (B 0 65 (P 0x7a) (X 0 LeafCert.inExtraK0)) (P 0x83))) (P 0x8c85a39f8a8477)),(B 0x8f7f7c7a7776716d 51 D (P 0x8583)),(P 0x85807c),(P 0x82807e7c7776747371),(P 0x85807c),(B 0x686261 51 (P 0x7d77757471706b65) (B 0x81 47 (P 0xb4847a7574706c67) (B 0x67 60 (P 0x827fafaeab8e8d8c8a867e7776) (B 0xa08d8a83777470 65 (P 0x85807a6b) (B 0x8580716b 50 (P 0x6a) (P 0x8b7a)))))),(B 0x8f72 60 D (B 0x74ac9e8a 47 (P 0x6c6a) (P 0x8783807a76716a)))]]

theorem checkHp0_p45_42 : checkHp0Cert (45) 0x582100c840924204224 42 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [47,50,51,60,65,71,72,74] hp0Cert_p45_42 = true := by rfl

def hp0Cert_p45_47 : List (List CertTree) :=
[[(P 0x8b8a),(P 0x8a896d6a6967)],[(B 0x8b85 51 (P 0x83) (P 0x88)),(P 0x7c7a7671),(P 0x8985)],[(P 0x8b84),(P 0x84),(P 0x706d6c6a6865)],[(B 0x847d7b7875726f6d6c 60 (P 0x8a) D),(P 0x84),(P 0x7774),(P 0x7a7675),(P 0x8784)],[(P 0xa7817e706c67),(P 0x78),(B 0x89807e7c767573716c 60 (P 0x836e) D),(B 0x8f87868076757271 51 (P 0x6e) (P 0x8381))]]

theorem checkHp0_p45_47 : checkHp0Cert (45) 0x582100c840924204224 47 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [50,51,60,65,71,72,74] hp0Cert_p45_47 = true := by rfl

def hp0Cert_p45_50 : List (List CertTree) :=
[[(P 0x89)],[(P 0x89)],[(P 0x87),(P 0x6c),(P 0x8b8883)],[(P 0x8783),(P 0x84),(P 0x8783)],[(B 0x8f81807a71706f 60 (P 0x868274) D)]]

theorem checkHp0_p45_50 : checkHp0Cert (45) 0x582100c840924204224 50 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [51,60,65,71,72,74] hp0Cert_p45_50 = true := by rfl

def hp0Cert_p45_51 : List (List CertTree) :=
[[],[(P 0x8483828077)],[(P 0x85766f6e)],[(P 0x87)],[(P 0x737170)]]

theorem checkHp0_p45_51 : checkHp0Cert (45) 0x582100c840924204224 51 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [60,65,71,72,74] hp0Cert_p45_51 = true := by rfl

def hp0Cert_p45_60 : List (List CertTree) :=
[[],[(P 0x8b89)],[(P 0x8988),(P 0x8d8c8b86)],[(P 0x8b8986858382807f)]]

theorem checkHp0_p45_60 : checkHp0Cert (45) 0x582100c840924204224 60 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [65,71,72,74] hp0Cert_p45_60 = true := by rfl

def hp0Cert_p45_65 : List (List CertTree) :=
[]

theorem checkHp0_p45_65 : checkHp0Cert (45) 0x582100c840924204224 65 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [71,72,74] hp0Cert_p45_65 = true := by rfl

def hp0Cert_p45_71 : List (List CertTree) :=
[]

theorem checkHp0_p45_71 : checkHp0Cert (45) 0x582100c840924204224 71 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [72,74] hp0Cert_p45_71 = true := by rfl

def hp0Cert_p45_72 : List (List CertTree) :=
[]

theorem checkHp0_p45_72 : checkHp0Cert (45) 0x582100c840924204224 72 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [74] hp0Cert_p45_72 = true := by rfl

def hp0Cert_p45_74 : List (List CertTree) :=
[]

theorem checkHp0_p45_74 : checkHp0Cert (45) 0x582100c840924204224 74 (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) [] hp0Cert_p45_74 = true := by rfl

def treeCert_p45 : List (List (List CertTree)) := [hp0Cert_p45_2,hp0Cert_p45_5,hp0Cert_p45_9,hp0Cert_p45_14,hp0Cert_p45_21,hp0Cert_p45_26,hp0Cert_p45_29,hp0Cert_p45_32,hp0Cert_p45_35,hp0Cert_p45_42,hp0Cert_p45_47,hp0Cert_p45_50,hp0Cert_p45_51,hp0Cert_p45_60,hp0Cert_p45_65,hp0Cert_p45_71,hp0Cert_p45_72,hp0Cert_p45_74]

theorem checkTree_p45 : checkForSCert (45) (inExtraK0 (45)) (inExtra (45)) (inLoss (45)) treeCert_p45 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(45 : Int))) = 0x582100c840924204224 := by rfl
  have hA : (Nat.land 0x582100c840924204224 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x582100c840924204224 = [2,5,9,14,21,26,29,32,35,42,47,50,51,60,65,71,72,74] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p45
  refine checkForSCertLoop_cons checkHp0_p45_2 ?_
  refine checkForSCertLoop_cons checkHp0_p45_5 ?_
  refine checkForSCertLoop_cons checkHp0_p45_9 ?_
  refine checkForSCertLoop_cons checkHp0_p45_14 ?_
  refine checkForSCertLoop_cons checkHp0_p45_21 ?_
  refine checkForSCertLoop_cons checkHp0_p45_26 ?_
  refine checkForSCertLoop_cons checkHp0_p45_29 ?_
  refine checkForSCertLoop_cons checkHp0_p45_32 ?_
  refine checkForSCertLoop_cons checkHp0_p45_35 ?_
  refine checkForSCertLoop_cons checkHp0_p45_42 ?_
  refine checkForSCertLoop_cons checkHp0_p45_47 ?_
  refine checkForSCertLoop_cons checkHp0_p45_50 ?_
  refine checkForSCertLoop_cons checkHp0_p45_51 ?_
  refine checkForSCertLoop_cons checkHp0_p45_60 ?_
  refine checkForSCertLoop_cons checkHp0_p45_65 ?_
  refine checkForSCertLoop_cons checkHp0_p45_71 ?_
  refine checkForSCertLoop_cons checkHp0_p45_72 ?_
  refine checkForSCertLoop_cons checkHp0_p45_74 ?_
  rfl

def treeCert_p47 : List (List (List CertTree)) :=
[[[],[(P 0x908b8582817c7b78767572706f6d6c6967)],[(P 0x8b8784817f7e7c78767572706d6c67),(P 0xa39d948e8b857c7b7672706d6c69676361)],[(P 0x767372706c6a696764635e5b5a58),(P 0xaea39a8d8b85827672706d6967615e)],[(P 0x82817f7c7673706d6a6764635e5b5857524f4e4c),(P 0x7b76736f6c6a69676463615e585752),(P 0x5a5857),(B 0xd0cdbe877c736d6a6764615e5b58524f4e4c49484642 24 (P 0xb29f998a81) (P 0x827f7057))]],[[],[(X 0xa3948e8b8885817f7b7672706c696766646361 (LeafCert.neither [44,50] [(29,[(11,1)])] [44,50] [[(29,1),(35,1),(44,1),(66,1),(72,1),(81,1)],[(29,-1),(35,-1),(50,1),(51,1),(57,1),(59,1),(72,-1),(81,-1)]] 0x40a0c100000000000 1 [(11,3)]))],[(B 0xb1acab8a827c7b6a69646160 39 (X 0x9c8b84 (LeafCert.inExtraNotLoss 0x8100040a0c100000000000 1 [(-1,-2)])) (K 0x8b87847f78)),(X 0xc1b2a9a29c8d8b878482767573706c69676664615d5b (LeafCert.neither [14,44] [] [14,44] [[(14,1),(29,1),(50,1),(81,1),(96,1),(117,1)],[(44,1),(51,1),(59,1),(66,1),(80,1),(87,1)]] 0x20000100830004080c100020004000 1 []))],[(P 0xa09c8784827c75676463616058555452),(P 0x858281767270),(P 0x9f8e8a88847b787672706a6967646361605d58)]],[[(K 0x8d8b88877e7c72706c6a6967)],[(P 0x84817e7c78757372706f6c6a67),(P 0x87817f7c7b78757372706f6c6a696766646360)]],[[],[(P 0x81)]],[[]],[]]

theorem checkTree_p47 : checkForSCert (47) (inExtraK0 (47)) (inExtra (47)) (inLoss (47)) treeCert_p47 = true := by rfl

def hp1Cert_p48_2_9 : List CertTree :=
[]

theorem checkHp1_p48_2_9 : checkKAll (48) (59) 2 9 (Nat.land 0x800a00908125020a04 (rangeMask 2 9)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_9 = true := by rfl

def hp1Cert_p48_2_11 : List CertTree :=
[]

theorem checkHp1_p48_2_11 : checkKAll (48) (61) 2 11 (Nat.land 0x800a00908125020a04 (rangeMask 2 11)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 11)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 11)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 11)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_11 = true := by rfl

def hp1Cert_p48_2_17 : List CertTree :=
[]

theorem checkHp1_p48_2_17 : checkKAll (48) (67) 2 17 (Nat.land 0x800a00908125020a04 (rangeMask 2 17)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (peelOutside (67) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_17 = true := by rfl

def hp1Cert_p48_2_24 : List CertTree :=
[(B 0xa38d8c847e7c 9 D (K 0x81))]

theorem checkHp1_p48_2_24 : checkKAll (48) (74) 2 24 (Nat.land 0x800a00908125020a04 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_24 = true := by rfl

def hp1Cert_p48_2_26 : List CertTree :=
[(P 0x8a84827e7d7c787574)]

theorem checkHp1_p48_2_26 : checkKAll (48) (76) 2 26 (Nat.land 0x800a00908125020a04 (rangeMask 2 26)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 26)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_26 = true := by rfl

def hp1Cert_p48_2_29 : List CertTree :=
[(P 0x847e7a7875),(B 0x8a827a78757470 9 (P 0x848371) (B 0x83 24 (P 0x816f) D))]

theorem checkHp1_p48_2_29 : checkKAll (48) (79) 2 29 (Nat.land 0x800a00908125020a04 (rangeMask 2 29)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_29 = true := by rfl

def hp1Cert_p48_2_32 : List CertTree :=
[(B 0x84807c78777675 17 D (B 0 11 (K 0x7f73) (K 0x7f73))),(B 0x8a7d78706e69 9 (P 0x716b65) (B 0x75 24 (P 0x726c66) D)),(B 0x78756e69 24 (P 0x84806c) (B 0x807a72 9 (P 0x836b) D))]

theorem checkHp1_p48_2_32 : checkKAll (48) (82) 2 32 (Nat.land 0x800a00908125020a04 (rangeMask 2 32)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_32 = true := by rfl

def hp1Cert_p48_2_39 : List CertTree :=
[(P 0x81716f),(B 0x8c78756f 9 (P 0x8573) (B 0x85 24 (B 0 17 (P 0x8e) (P 0x84)) D)),(P 0x7b7875),(B 0x7e 26 (P 0x827f) (P 0x8d7f)),(B 0x8f7c7877756f 24 D D)]

theorem checkHp1_p48_2_39 : checkKAll (48) (89) 2 39 (Nat.land 0x800a00908125020a04 (rangeMask 2 39)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_39 = true := by rfl

def hp1Cert_p48_2_44 : List CertTree :=
[(B 0x8a7875706b696563 24 (P 0x6f) (P 0x7e)),(B 0x78756b69 24 (B 0x847e74726f 26 D (P 0x70)) D),(P 0x76757472706b),(B 0x90847e787574 17 D (K 0)),(P 0x767573),(P 0x76757472706b),(B 0x78756b 24 (B 0x90847e7472 26 (P 0x76) (B 0x70 17 D (B 0 29 D (K 0)))) D),(B 0x78756f6b6964 24 (P 0x8381) (B 0x86 9 (P 0x7765) D))]

theorem checkHp1_p48_2_44 : checkKAll (48) (94) 2 44 (Nat.land 0x800a00908125020a04 (rangeMask 2 44)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_44 = true := by rfl

def hp1Cert_p48_2_47 : List CertTree :=
[(P 0x84787675),(B 0x78756968635f5b5a 24 (B 0x847a72716765 29 (B 0x8e8576 17 D (B 0 26 D (B 0 32 D (X 0 LeafCert.inExtraK0)))) (P 0x6d)) D),(B 0x8578757372716968635f 24 (P 0x6b65) D),(P 0x837a78767572),(B 0x83787570696867 17 (P 0x73716d6a) (P 0x8e8886827f76736d)),(B 0x837875696863 24 (B 0x8d7a7165 17 D (B 0x857c 26 (P 0x70) (X 0 LeafCert.inExtraK0))) D),(B 0x78757372716968635f 24 (P 0x6b65) D),(B 0x89837875696867 24 D D),(B 0x786968615f5a 9 (P 0x7471706b625c) (B 0 24 (B 0x7a716b 17 D (B 0xb08481 29 D (P 0x6d))) D))]

theorem checkHp1_p48_2_47 : checkKAll (48) (97) 2 47 (Nat.land 0x800a00908125020a04 (rangeMask 2 47)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_47 = true := by rfl

def hp1Cert_p48_2_57 : List CertTree :=
[(B 0x6f6a6160 24 (P 0x8d8c878478b6b0ad7b63) D),(B 0x8a605e5b 24 (P 0x86706f6d6b6961) D),(P 0x867774706f6c6b),(B 0xa88a89836f605e 24 (P 0x7e7061) D),(B 0x7876746f6b6a 24 D D),(B 0x8c8a7d7168605f5e5b 24 (P 0x7a706a61) D)]

theorem checkHp1_p48_2_57 : checkKAll (48) (107) 2 57 (Nat.land 0x800a00908125020a04 (rangeMask 2 57)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_57 = true := by rfl

def hp1Cert_p48_2_59 : List CertTree :=
[(P 0x8c8a868478756b69686563615e5c5a565554),(B 0x78777570696563615e5c 24 (P 0x74716d62) D),(B 0x787775727169 17 D (B 0x74 29 (P 0x83) (B 0x8d 26 D (B 0 32 (K 0x6d6a) (K 0x6d6a))))),(B 0x75716f6964 24 (B 0x7e74 17 (B 0 26 D (B 0 29 D (B 0 32 D (K 0)))) (P 0x81)) D),(B 0x78777570696563615e5c 24 (P 0x74716d62) D),(B 0x786964615c 24 (B 0x777165 17 (P 0x8074) (B 0x8481 39 D (B 0x75 29 (B 0x76 32 D (B 0x6a 26 D (B 0 44 D (X 0 LeafCert.inExtraK0)))) (P 0x83)))) D),(P 0x8a74716f6c6a696564)]

theorem checkHp1_p48_2_59 : checkKAll (48) (109) 2 59 (Nat.land 0x800a00908125020a04 (rangeMask 2 59)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_59 = true := by rfl

def hp1Cert_p48_2_71 : List CertTree :=
[(P 0xad8c8a786968635c5a595452504b),(B 0x685954504c4b49474342 24 (P 0x77726b6a6967656261584d) D),(B 0x7872696863615a59545250 24 (P 0x7470656462565553) D),(P 0x787773726b6968),(B 0x8a68595452504f4e 24 (P 0x62615e5d53) D),(B 0x7869685a595854504c4b4947 24 (P 0x73726b6a654d) D)]

theorem checkHp1_p48_2_71 : checkKAll (48) (121) 2 71 (Nat.land 0x800a00908125020a04 (rangeMask 2 71)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_2_71 = true := by rfl

def hp0Cert_p48_2 : List (List CertTree) := [hp1Cert_p48_2_9,hp1Cert_p48_2_11,hp1Cert_p48_2_17,hp1Cert_p48_2_24,hp1Cert_p48_2_26,hp1Cert_p48_2_29,hp1Cert_p48_2_32,hp1Cert_p48_2_39,hp1Cert_p48_2_44,hp1Cert_p48_2_47,hp1Cert_p48_2_57,hp1Cert_p48_2_59,hp1Cert_p48_2_71]

theorem checkHp0_p48_2 : checkHp0Cert (48) 0x800a00908125020a04 2 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [9,11,17,24,26,29,32,39,44,47,57,59,71] hp0Cert_p48_2 = true := by
  unfold hp0Cert_p48_2
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_11 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_2_71 ?_
  rfl

def hp1Cert_p48_9_11 : List CertTree :=
[]

theorem checkHp1_p48_9_11 : checkKAll (48) (68) 9 11 (Nat.land 0x800a00908125020a04 (rangeMask 9 11)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 11)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 11)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 11)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_11 = true := by rfl

def hp1Cert_p48_9_17 : List CertTree :=
[(P 0x8c8b)]

theorem checkHp1_p48_9_17 : checkKAll (48) (74) 9 17 (Nat.land 0x800a00908125020a04 (rangeMask 9 17)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_17 = true := by rfl

def hp1Cert_p48_9_24 : List CertTree :=
[(P 0x8c8b8483),(P 0x87)]

theorem checkHp1_p48_9_24 : checkKAll (48) (81) 9 24 (Nat.land 0x800a00908125020a04 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_24 = true := by rfl

def hp1Cert_p48_9_26 : List CertTree :=
[]

theorem checkHp1_p48_9_26 : checkKAll (48) (83) 9 26 (Nat.land 0x800a00908125020a04 (rangeMask 9 26)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 26)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 26)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_26 = true := by rfl

def hp1Cert_p48_9_29 : List CertTree :=
[(P 0x8b),(P 0x7b7a77),(B 0x868382807b7a77747170 17 (P 0x8f84) (P 0x948f))]

theorem checkHp1_p48_9_29 : checkKAll (48) (86) 9 29 (Nat.land 0x800a00908125020a04 (rangeMask 9 29)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_29 = true := by rfl

def hp1Cert_p48_9_32 : List CertTree :=
[(P 0x8685848380),(P 0x8685848380),(P 0x7b7776716c6b676564),(B 0xaaa3a19b8c8a8583807e7c7a7775716e6b6867 26 (P 0x86) (P 0x8e))]

theorem checkHp1_p48_9_32 : checkKAll (48) (89) 9 32 (Nat.land 0x800a00908125020a04 (rangeMask 9 32)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_32 = true := by rfl

def hp1Cert_p48_9_39 : List CertTree :=
[(B 0x83807e75 17 (P 0x78) (P 0x8c9d86)),(P 0x878583807e7c)]

theorem checkHp1_p48_9_39 : checkKAll (48) (96) 9 39 (Nat.land 0x800a00908125020a04 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_39 = true := by rfl

def hp1Cert_p48_9_44 : List CertTree :=
[(B 0x83807e7471 26 (P 0x7d) (P 0x90)),(P 0x85847872706d6b),(P 0x80766f6b666562),(P 0x7d),(P 0x80766f6b6662),(P 0x948f8c8783807271706b6968676562),(P 0x8985838075716c6b68)]

theorem checkHp1_p48_9_44 : checkKAll (48) (101) 9 44 (Nat.land 0x800a00908125020a04 (rangeMask 9 44)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_44 = true := by rfl

def hp1Cert_p48_9_47 : List CertTree :=
[(B 0x8d7e76716c 26 D (P 0x908c807d)),(P 0x78767271),(B 0xa18c7776716b 29 (P 0x7a) (P 0x9d8e8b807c)),(P 0x7e7d6f),(B 0x8c7776716b 17 (P 0x8580) (P 0x7f72)),(B 0x8580767271 26 D (P 0x867d)),(B 0xa28374716d 26 (P 0x7b7770) (P 0x8e8d8c857d))]

theorem checkHp1_p48_9_47 : checkKAll (48) (104) 9 47 (Nat.land 0x800a00908125020a04 (rangeMask 9 47)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 47)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_47 = true := by rfl

def hp1Cert_p48_9_59 : List CertTree :=
[(B 0x877872696563615e5c 26 (B 0x64 39 (P 0x6f6d) (B 0x84 24 (P 0x867e) (P 0x8f8d))) (P 0x8f847d706d6b6864)),(B 0x7b6b686562615e5c5b 26 (P 0x7c767472716d6c64) (B 0xa486746d 32 (P 0x8b807f787371) (B 0x7c 29 (B 0 39 (P 0xb1a39e8f857a) (X 0x8e8584757167 LeafCert.inExtraK0)) (B 0xb176 39 (P 0x8985847f75) (P 0x84807f7a))))),(P 0x7d7b767271),(P 0x7a757471),(P 0x6e6d),(P 0x7a757471),(B 0x8a6b686562615e5c5b 26 (P 0x7d767472716d6c64) (B 0xa486746d 32 (P 0x8c807f787371) (B 0x7c 29 (B 0 39 (P 0xa3948f898571) (P 0x7a757167)) (B 0xb176 39 (P 0x7a75) (P 0x85847f))))),(B 0x6a 26 (P 0x7b76) (B 0xb18c7d766d 29 (P 0x807c74) (P 0xa3a085)))]

theorem checkHp1_p48_9_59 : checkKAll (48) (116) 9 59 (Nat.land 0x800a00908125020a04 (rangeMask 9 59)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 59)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 59)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_59 = true := by rfl

def hp1Cert_p48_9_71 : List CertTree :=
[(P 0x6c4b),(P 0xa587827872696863615c5a59555250),(B 0xbe897b77685c59565352504f 26 (P 0x7271636258) (B 0x8273 39 (P 0x8174726765) (P 0xa39f908e8d86817470))),(P 0x7c6f686664615c),(P 0x6e686461),(P 0x727167),(P 0x7a7574716d6a6864),(P 0x787774716362615f5e5c5956),(B 0x74beafa78a897a716865625e5c59565352504f 39 (P 0x7e) (P 0x86))]

theorem checkHp1_p48_9_71 : checkKAll (48) (128) 9 71 (Nat.land 0x800a00908125020a04 (rangeMask 9 71)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 71)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 71)) (48))))) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) hp1Cert_p48_9_71 = true := by rfl

def hp0Cert_p48_9 : List (List CertTree) := [hp1Cert_p48_9_11,hp1Cert_p48_9_17,hp1Cert_p48_9_24,hp1Cert_p48_9_26,hp1Cert_p48_9_29,hp1Cert_p48_9_32,hp1Cert_p48_9_39,hp1Cert_p48_9_44,hp1Cert_p48_9_47,hp1Cert_p48_9_59,hp1Cert_p48_9_71]

theorem checkHp0_p48_9 : checkHp0Cert (48) 0x800a00908125020a04 9 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [11,17,24,26,29,32,39,44,47,57,59,71] hp0Cert_p48_9 = true := by
  unfold hp0Cert_p48_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_11 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_47 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p48_9_71 ?_
  rfl

def hp0Cert_p48_11 : List (List CertTree) :=
[[(K 0x908e8887858482)],[],[(P 0x84838281807f7e7c7b7a766b),(B 0x72b285837e7d7b75746c 17 (P 0xb88b88878276) (P 0x76736d6a64))],[(B 0x8e8b87848281807c777673726e 24 (P 0x6f) D),(B 0x8d8c85807e7c7b777673 17 D (K 0x8281)),(B 0x958e858281807c7b777673726e 24 (P 0x6f) D),(B 0x8c837e7b766e 17 D (B 0xa38f8b88878573 24 (P 0x72) D))],[(B 0x8784827d7875706f 24 D D),(P 0x8c8b85827f7e7b757473),(P 0x8988857e7b767573666460),(B 0xa18f8c847c78736f6e6c 24 D D)],[(B 0x87857270 24 (B 0x827e7b7a7774 26 D (P 0x7f)) D),(B 0xa18f8c85807e7b77747372 26 D (P 0x86)),(B 0xa18c876c 24 (B 0x7f7e7c7b77746b 26 D (P 0x86)) D),(B 0x89836f6c67 29 (B 0x7b7a7675 32 (B 0x857c736a 17 D (P 0x78)) (P 0x8c85807c736a)) (P 0x7e7a75))],[(B 0x7d7868635f 24 (B 0x82b57b7a74717065 29 (B 0x7e76 26 D (B 0 32 D (B 0 39 D (X 0 LeafCert.inExtraK0)))) (P 0x7c76)) D),(B 0x7e7d7c7b7a777472 29 (B 0x8576 26 D (B 0 32 D (X 0 LeafCert.inExtraK0))) (P 0x8376)),(B 0x9e86837d75726f6d 24 D D),(B 0x8c7d68 24 (B 0xb27e7b7a777471 17 (P 0x85826a) (P 0x9a8e7f6a)) D)],[(B 0x8a87786964 47 (P 0xa190807d7168) (B 0x67 24 (B 0xb57a71 29 D (P 0x9d9490)) D)),(P 0x777473706d6b),(B 0xb6867d7b6d 24 (P 0x8fa2a1908d7e746f) D),(P 0x716f6d6c),(P 0x827c7877766e6d6c),(P 0x716f6d6c),(B 0xa1908c8a807d73716d68 24 (P 0x7a) D)],[(B 0x89877869685954504c4b4947 24 (P 0x7b716b6a674d) D),(P 0x7b7271)]]

theorem checkHp0_p48_11 : checkHp0Cert (48) 0x800a00908125020a04 11 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [17,24,26,29,32,39,44,47,57,59,71] hp0Cert_p48_11 = true := by rfl

def hp0Cert_p48_17 : List (List CertTree) :=
[[],[(P 0x8a8887868482)],[(P 0x866564),(P 0x706f6d696764)],[(P 0x8281807f7c78777673726e6d6a6967),(B 0x878581807e787672706e69 24 (P 0x6b62) D)],[],[(B 0x8f87848178776f6b6963 32 D (B 0x90 26 (P 0x76) (B 0x7f 29 D (K 0)))),(B 0x848380787573 24 D D)],[(B 0x817d7a7874 32 D (B 0x8f85 29 (B 0x9076 26 (P 0x73) (B 0 39 D (X 0 LeafCert.inExtraK0))) (P 0x7c76))),(B 0x7d7869685f5a5251 24 (B 0x85817a7471706b53 39 D (B 0x8f84 26 (P 0x73) (P 0x88))) D)],[(P 0x7153)],[(B 0xa5877b7a7877706b696563615e5c5a 26 (P 0x7667) (B 0 39 (B 0x81 29 D (B 0 32 (B 0 44 (B 0 47 D (K 0)) (P 0x7f)) (P 0x8f))) (B 0x8481 32 D (B 0x90 44 D (B 0x6d 29 (B 0x8d 47 (X 0x6a LeafCert.inExtraK0) (P 0x836a)) (B 0x8d 47 (P 0x836a) (K 0x6a))))))),(B 0x8a5d5c5a4946 24 (P 0x4a) D)],[(P 0x878281786b6968)]]

theorem checkHp0_p48_17 : checkHp0Cert (48) 0x800a00908125020a04 17 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [24,26,29,32,39,44,47,57,59,71] hp0Cert_p48_17 = true := by rfl

def hp0Cert_p48_24 : List (List CertTree) :=
[[],[(P 0x7d)],[(P 0x8d8c82807f7c)],[(P 0x7d74),(P 0x8988868581807e7a),(P 0x78)],[(P 0x887d767471),(B 0x908e8d86858483807b7a7574716f6d6b 32 (P 0x73) (K 0x77)),(B 0xa28e8c87867f6e6b 29 D (K 0x83)),(P 0x8988858483807c7a7574716c6b)],[(B 0x86837f7d7c7a77 32 D (B 0x9085 39 D (X 0 LeafCert.inExtraK0))),(B 0x8c867f7e7d7a777471705e52 32 (B 0 29 (B 0 39 (X 0 LeafCert.inExtraK0) (P 0x88)) (P 0x85)) (B 0x9d8e 39 D (P 0x8880)))],[(B 0x847b7a7775706b6665615e5d5c 32 (P 0x9a909d8c7f726d) (B 0x8f7f6f6d 26 (P 0x6c) (B 0x908d 47 (B 0x71 39 D (B 0 44 D (X 0 LeafCert.inExtraK0))) (P 0x7c71)))),(B 0xa39d908c877a7877706e6d6b696561605c 39 D (B 0x8f 44 D (B 0x74 26 D (B 0 47 D (K 0))))),(P 0x84837574716c6b6a6765605e5c),(P 0x84837574716c6b6a6765605e5c),(P 0x877d7c7b7a78776b6564615f5e5c)],[(P 0x8a8076747271),(P 0x7574716f6b),(P 0x96908770),(P 0x8583817a777371),(P 0x817f77),(B 0x7b77716b6a686562615e59 47 (P 0x7d7c) (P 0x9a8b7c))]]

theorem checkHp0_p48_24 : checkHp0Cert (48) 0x800a00908125020a04 24 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [26,29,32,39,44,47,57,59,71] hp0Cert_p48_24 = true := by rfl

def hp0Cert_p48_26 : List (List CertTree) :=
[]

theorem checkHp0_p48_26 : checkHp0Cert (48) 0x800a00908125020a04 26 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [29,32,39,44,47,57,59,71] hp0Cert_p48_26 = true := by rfl

def hp0Cert_p48_29 : List (List CertTree) :=
[]

theorem checkHp0_p48_29 : checkHp0Cert (48) 0x800a00908125020a04 29 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [32,39,44,47,57,59,71] hp0Cert_p48_29 = true := by rfl

def hp0Cert_p48_32 : List (List CertTree) :=
[]

theorem checkHp0_p48_32 : checkHp0Cert (48) 0x800a00908125020a04 32 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [39,44,47,57,59,71] hp0Cert_p48_32 = true := by rfl

def hp0Cert_p48_39 : List (List CertTree) :=
[]

theorem checkHp0_p48_39 : checkHp0Cert (48) 0x800a00908125020a04 39 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [44,47,57,59,71] hp0Cert_p48_39 = true := by rfl

def hp0Cert_p48_44 : List (List CertTree) :=
[]

theorem checkHp0_p48_44 : checkHp0Cert (48) 0x800a00908125020a04 44 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [47,57,59,71] hp0Cert_p48_44 = true := by rfl

def hp0Cert_p48_47 : List (List CertTree) :=
[]

theorem checkHp0_p48_47 : checkHp0Cert (48) 0x800a00908125020a04 47 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [57,59,71] hp0Cert_p48_47 = true := by rfl

def hp0Cert_p48_57 : List (List CertTree) :=
[]

theorem checkHp0_p48_57 : checkHp0Cert (48) 0x800a00908125020a04 57 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [59,71] hp0Cert_p48_57 = true := by rfl

def hp0Cert_p48_59 : List (List CertTree) :=
[]

theorem checkHp0_p48_59 : checkHp0Cert (48) 0x800a00908125020a04 59 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [71] hp0Cert_p48_59 = true := by rfl

def hp0Cert_p48_71 : List (List CertTree) :=
[]

theorem checkHp0_p48_71 : checkHp0Cert (48) 0x800a00908125020a04 71 (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) [] hp0Cert_p48_71 = true := by rfl

def treeCert_p48 : List (List (List CertTree)) := [hp0Cert_p48_2,hp0Cert_p48_9,hp0Cert_p48_11,hp0Cert_p48_17,hp0Cert_p48_24,hp0Cert_p48_26,hp0Cert_p48_29,hp0Cert_p48_32,hp0Cert_p48_39,hp0Cert_p48_44,hp0Cert_p48_47,hp0Cert_p48_57,hp0Cert_p48_59,hp0Cert_p48_71]

theorem checkTree_p48 : checkForSCert (48) (inExtraK0 (48)) (inExtra (48)) (inLoss (48)) treeCert_p48 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(48 : Int))) = 0x800a00908125020a04 := by rfl
  have hA : (Nat.land 0x800a00908125020a04 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x800a00908125020a04 = [2,9,11,17,24,26,29,32,39,44,47,57,59,71] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p48
  refine checkForSCertLoop_cons checkHp0_p48_2 ?_
  refine checkForSCertLoop_cons checkHp0_p48_9 ?_
  refine checkForSCertLoop_cons checkHp0_p48_11 ?_
  refine checkForSCertLoop_cons checkHp0_p48_17 ?_
  refine checkForSCertLoop_cons checkHp0_p48_24 ?_
  refine checkForSCertLoop_cons checkHp0_p48_26 ?_
  refine checkForSCertLoop_cons checkHp0_p48_29 ?_
  refine checkForSCertLoop_cons checkHp0_p48_32 ?_
  refine checkForSCertLoop_cons checkHp0_p48_39 ?_
  refine checkForSCertLoop_cons checkHp0_p48_44 ?_
  refine checkForSCertLoop_cons checkHp0_p48_47 ?_
  refine checkForSCertLoop_cons checkHp0_p48_57 ?_
  refine checkForSCertLoop_cons checkHp0_p48_59 ?_
  refine checkForSCertLoop_cons checkHp0_p48_71 ?_
  rfl

end Gk04
