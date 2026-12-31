import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p35_24_30 : List CertTree :=
[]

theorem checkHp1_p35_24_30 : checkKAll (35) (89) 24 30 (Nat.land 0x1201001208048041008201 (rangeMask 24 30)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_30 = true := by rfl

def hp1Cert_p35_24_39 : List CertTree :=
[(P 0x9788878482817b7875706f6664)]

theorem checkHp1_p35_24_39 : checkKAll (35) (98) 24 39 (Nat.land 0x1201001208048041008201 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_39 = true := by rfl

def hp1Cert_p35_24_42 : List CertTree :=
[(P 0xac9a9794918a8785827c7876756f6d6c6a666463605e5d),(B 0x8273706f6d6764 30 (X 0x8a8778 LeafCert.inExtraK0) (X 0x9a8d8a756963 (LeafCert.neither [47,66] [(29,[(8,-1)]),(50,[(-7,-1),(11,1)]),(14,[(-7,-1)]),(44,[(-13,-1)])] [47,66] [[(14,-1),(17,1),(29,1),(32,-1),(35,1),(44,2),(47,1),(50,-1),(51,-1),(54,2),(72,2),(81,1),(87,-1)],[(29,-1),(32,1),(44,-1),(50,1),(51,1),(54,-1),(66,1),(72,-1)]] 0 1 [(-13,-3),(-7,-2),(11,2)])))]

theorem checkHp1_p35_24_42 : checkKAll (35) (101) 24 42 (Nat.land 0x1201001208048041008201 (rangeMask 24 42)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 42)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_42 = true := by rfl

def hp1Cert_p35_24_51 : List CertTree :=
[(B 0x888785827f7c736d6a67645b5855 42 (B 0x84 39 (P 0x7b78756f6966605d5a57) (P 0xa97e7b7566605a57)) (B 0xaca0846654 39 (K 0x6c635d5a57) (P 0x605d5a57))),(P 0x87817e7c7b787573706f6d6c696766645a58),(B 0x877f78766a6966645b5855 39 (P 0x827c7b736f6d605a57) (P 0x888482817c7b7573726f6c636057))]

theorem checkHp1_p35_24_51 : checkKAll (35) (110) 24 51 (Nat.land 0x1201001208048041008201 (rangeMask 24 51)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_51 = true := by rfl

def hp1Cert_p35_24_57 : List CertTree :=
[(B 0x8a8778736d6a696766645e5b5554 39 (P 0x75) (B 0x88 42 (P 0x6f6c) (P 0x8176726c))),(B 0x766f675e 30 (P 0x7e7b78756d6a666460) (K 0x73b8a9a3949388847b75706d646360)),(B 0x675e 30 (P 0x85817b787675706f6d6a666460) (K 0x858482817e7b767573706f6d6a69646360)),(B 0x8778736d6a696764575554 42 (P 0x85827b7675) (B 0x75 39 (P 0x6f6c) (K 0x827e766c)))]

theorem checkHp1_p35_24_57 : checkKAll (35) (116) 24 57 (Nat.land 0x1201001208048041008201 (rangeMask 24 57)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_57 = true := by rfl

def hp1Cert_p35_24_60 : List CertTree :=
[(B 0x706a696764 42 (P 0x817ea9a3a08a766f) (P 0x9a968a858482766f)),(P 0x97948584827f7b78767573706d696764635e5b5a58575452),(B 0x6d6a67645b5857524b49 39 (B 0xc181b2a39d9a88878584827f7c76734e 42 (P 0x51) (P 0x51)) (B 0x9d94878584827c7b7372696360544e 42 (P 0x6f5a51) (P 0x6f5a51))),(B 0x67645e5b524946 30 (B 0x8a706a 51 (P 0xaca9a6a3a09d9a979488878584827f736d48) (B 0x6d4b48 42 (B 0xac9d9a979488878584827f736651 39 (P 0x54) (P 0x57)) (P 0xa39788878584736f5dc1be9d827f6651))) (B 0x8885827fa8a29f8a706a635145 39 (P 0x816c) (P 0x876c)))]

theorem checkHp1_p35_24_60 : checkKAll (35) (119) 24 60 (Nat.land 0x1201001208048041008201 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_60 = true := by rfl

def hp1Cert_p35_24_72 : List CertTree :=
[(B 0x5e585554 51 (B 0x706d6a6764 42 (P 0x8885827b787366) (B 0x7b 60 (P 0x82817f6f69) (B 0x7369 39 (P 0x8281) (P 0x827c)))) (B 0 39 (B 0x8a7c6d6a6764 60 (P 0x82736957) (B 0x8778 42 (P 0x7b766966) (P 0x817b695d))) (B 0x6d 57 (B 0x6a67645a 42 (P 0x73726c66) (P 0xb2a285827e7b7672)) (B 0x787267605a 42 (B 0x75 60 (P 0x9f94887c7b696357) (P 0x7bb1ab877c76706f)) (B 0xb288ab7b75 60 (P 0x817c7670) (P 0x81706964)))))),(B 0x8a6d5e554f 51 (P 0x978884c1b2aea293877c787664605b5a) (B 0x605a54 42 (P 0x756f6c6a665851) (P 0xaea39385847e76756f6c5d5851))),(B 0x5e 39 (P 0xa09484b8b2a385827b76736d6c67645855) (B 0x848175b8b5aca373bdb1ab9a85827c76676355 51 (P 0x54) (K 0x6d))),(B 0xbbb17f706d6a69665d5b58 39 (P 0x73) (K 0x9d88877e7c)),(B 0x6a5e554f 42 (B 0xa373b8b1a97b76675851 51 (P 0x756f6d6963605b) (P 0x7e6d6663605a54)) (B 0xaea281766d6c645851 51 (P 0x6966605d5b5a) (P 0x827e75726f605d5a54))),(B 0xb1705e5857524f 39 (B 0x9491878582a28d8a7f6d6a67 51 (P 0x54) (P 0x7b78695a)) (B 0 57 (P 0xaca09794918785a288827f766d6a674e) (P 0x817e7b78726fb2ac938a6c67604e)))]

theorem checkHp1_p35_24_72 : checkKAll (35) (131) 24 72 (Nat.land 0x1201001208048041008201 (rangeMask 24 72)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_72 = true := by rfl

def hp1Cert_p35_24_81 : List CertTree :=
[(B 0x64615e5b 42 (P 0xab72706f6c66) (B 0x70 60 (P 0x7875726f6c69) (B 0 57 (P 0xa9a896908a75) (P 0x848275)))),(B 0x5a57 60 (P 0x6f605e5b) (B 0x8a5b 42 (P 0x726fafac9d97847b6a5d58) (P 0x877e756fb29d847b736d6a5d58))),(B 0x7b5d5a5754 57 (P 0x87817e7c78766f6c6a69676355) (B 0x6c5e55 60 (P 0x6f6d6a6966605b52) (B 0x8584817c7670 51 (P 0x6664615b) (K 0x786f6d6158)))),(P 0x786f6d6c6a696766645b5a),(P 0x7f7e787675736d6c6a6967635d5a57),(B 0x7b78706d69605d 51 D (P 0x6c64)),(B 0x574b48 39 (B 0x6d6a6764615e5b5a58554c 42 (P 0x817f7b73) (P 0x6f69b27b5d)) (B 0x5a 57 (B 0xb78887817e786fc1b8aca37b756c6355 42 (B 0 51 D (P 0x6458)) (P 0x4f)) (B 0x75675e55 60 (P 0x7e737069605b52) (B 0x81 51 (P 0x87786d6964615b) (B 0x84787369615b 42 (P 0x726f6d6a6664) (P 0x7b766d6a5d584f))))))]

theorem checkHp1_p35_24_81 : checkKAll (35) (140) 24 81 (Nat.land 0x1201001208048041008201 (rangeMask 24 81)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_81 = true := by rfl

def t_p35_24_84_0 : CertTree := (B 0x5b5855544c494846 39 (B 0x81756d6c634e 72 (P 0x726764) (P 0x787264)) (B 0x67 51 (B 0x7c766a645e 42 (P 0x82817e736d) (P 0x8166)) (B 0 57 (B 0x87a888827c76726a645e5a 42 (P 0x66) (P 0x81)) (B 0x726d6c5a 60 (B 0x57 42 (B 0 72 (X 0x5d514b (LeafCert.neitherK0 [(86,[(-21,-1),(-15,1),(-10,-1),(-4,-1),(-3,-1),(3,-2)]),(81,[(-27,-1),(-21,-2),(-15,1),(-10,-1),(-4,-1),(3,-2)]),(80,[(-21,1),(-10,1),(-4,2),(3,1)]),(74,[(-10,1),(-4,3)]),(57,[(-21,1),(-15,1)]),(51,[(-21,1)]),(26,[(-4,1)])])) (X 0x9f82817c6f645d514b LeafCert.inExtraK0)) (B 0x7c76757069 72 (P 0x815e5d514b) (X 0x5e5d514b LeafCert.inExtraK0))) (B 0x6357 42 (P 0x817c76757069) (B 0x757069 72 (P 0x7b6f6a514b) (P 0x7b6a64514b)))))))
theorem ct_p35_24_84_0 : checkOneKTree (35) (143) 24 84 0x1201001208048041000000 0x1000000000000001000000 0x304a0190c32586024c908964000000 30 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) false t_p35_24_84_0 = true := by rfl
def t_p35_24_84_1 : CertTree := (B 0xa87b64 42 (P 0x72706a6766) (P 0xa39f99858166))
theorem ct_p35_24_84_1 : checkOneKTree (35) (143) 24 84 0x1201001208048041000000 0x1000000000000001000000 0x304a0190c32586024c908964000000 39 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) false t_p35_24_84_1 = true := by rfl
def t_p35_24_84_2 : CertTree := (B 0x7b6d6a6766645e5d5b585554 60 (P 0x6f6c) (P 0x7f7e7c70))
theorem ct_p35_24_84_2 : checkOneKTree (35) (143) 24 84 0x1201001208048041000000 0x1000000000000001000000 0x304a0190c32586024c908964000000 42 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) false t_p35_24_84_2 = true := by rfl
def t_p35_24_84_3 : CertTree := (P 0x878576706d6a676664635e5d5b58)
theorem ct_p35_24_84_3 : checkOneKTree (35) (143) 24 84 0x1201001208048041000000 0x1000000000000001000000 0x304a0190c32586024c908964000000 60 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) true t_p35_24_84_3 = true := by rfl
private abbrev v_p35_24_84_4 := verifyTree (35) (143) 24 84 12 true (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) 
def t_p35_24_84_4l : CertTree := (P 0x75726d6c664e)
theorem ct_p35_24_84_4l : v_p35_24_84_4 25 0x1001000000008001000000 0x1001001208048001000000 0x20020110c32486020c900004000000 0x200201104100000208800004000000 [(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)] t_p35_24_84_4l = true :=
  verifyTree_P (Pr1 := 0x1001000000008001000000) (Pc1 := 0x1001001208048001000000) (rem1 := 0x20020110c32086020c900004000000) (m1 := 0x200201104100000208800004000000) (c1 := [(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p35_24_84_4rl : CertTree := (B 0xab7b5d51 60 (P 0x827e7c7657) (P 0x70696357))
theorem ct_p35_24_84_4rl : v_p35_24_84_4 24 0x1001000000040001000000 0x1001001208040001000000 0x20020110c32406020c900004000000 0x200201104120040208800004000000 [(0x20040000000000000000,0),(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)] t_p35_24_84_4rl = true := by rfl
def t_p35_24_84_4rrl : CertTree := (P 0xb276737057)
theorem ct_p35_24_84_4rrl : v_p35_24_84_4 23 0x1001001000000001000000 0x1001001208000001000000 0x20020110432406020c800004000000 0x200201104124040208800004000000 [(0x200200004004000200000004000000,0),(0x20040000000000000000,0),(0x100100000008000000000000,0),(0x1000000000000800000000000,0)] t_p35_24_84_4rrl = true := by rfl
def t_p35_24_84_4rrr : CertTree := (B 0x84817e726357 51 D (B 0 57 D (K 0)))
theorem ct_p35_24_84_4rrr : v_p35_24_84_4 23 0x1001000000000001000000 0x1001000208000001000000 0x20020110432406020c800004000000 0x200201104124040208800004000000 [(0x200200004004000200000004000000,0),(0x20040000000000000000,0),(0x100100000008000000000000,0),(0x1000000000000800000000000,0)] t_p35_24_84_4rrr = true := by rfl
def t_p35_24_84_4rr : CertTree := (B 0x7b6a5d51 60 t_p35_24_84_4rrl t_p35_24_84_4rrr)
theorem ct_p35_24_84_4rr : v_p35_24_84_4 24 0x1001000000000001000000 0x1001001208000001000000 0x20020110c32406020c900004000000 0x200201104120040208800004000000 [(0x20040000000000000000,0),(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)] t_p35_24_84_4rr = true :=
  verifyTree_B (Pr1 := 0x1001000000000001000000) (Pc1 := 0x1001001208000001000000) (rem1 := 0x20020110c32406020c900004000000) (m1 := 0x200201104120040208800004000000) (c1 := [(0x20040000000000000000,0),(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)]) (r2 := 0x20020110432406020c800004000000) (m2 := 0x200201104124040208800004000000) (c2 := [(0x200200004004000200000004000000,0),(0x20040000000000000000,0),(0x100100000008000000000000,0),(0x1000000000000800000000000,0)]) rfl rfl rfl ct_p35_24_84_4rrl ct_p35_24_84_4rrr
def t_p35_24_84_4r : CertTree := (B 0x6d67 42 t_p35_24_84_4rl t_p35_24_84_4rr)
theorem ct_p35_24_84_4r : v_p35_24_84_4 25 0x1001000000000001000000 0x1001001208040001000000 0x20020110c32486020c900004000000 0x200201104100000208800004000000 [(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)] t_p35_24_84_4r = true :=
  verifyTree_B (Pr1 := 0x1001000000000001000000) (Pc1 := 0x1001001208040001000000) (rem1 := 0x20020110c32486020c900004000000) (m1 := 0x200201104100000208800004000000) (c1 := [(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)]) (r2 := 0x20020110c32406020c900004000000) (m2 := 0x200201104120040208800004000000) (c2 := [(0x20040000000000000000,0),(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)]) rfl rfl rfl ct_p35_24_84_4rl ct_p35_24_84_4rr
def t_p35_24_84_4 : CertTree := (B 0x645e5b5855544c 39 t_p35_24_84_4l t_p35_24_84_4r)
theorem ct_p35_24_84_4 : v_p35_24_84_4 26 0x1001000000000001000000 0x1001001208048001000000 0x20020190c32486024c908004000000 0x200200000000000000000004000000 [(0x200200000000000000000004000000,0)] t_p35_24_84_4 = true :=
  verifyTree_B (Pr1 := 0x1001000000000001000000) (Pc1 := 0x1001001208048001000000) (rem1 := 0x20020190c32486024c908004000000) (m1 := 0x200200000000000000000004000000) (c1 := [(0x200200000000000000000004000000,0)]) (r2 := 0x20020110c32486020c900004000000) (m2 := 0x200201104100000208800004000000) (c2 := [(0x100100000008000000000000,0),(0x4000000200000000000000,0),(0x1000000000000800000000000,0),(0x200200000000000000000004000000,0)]) rfl rfl rfl ct_p35_24_84_4l ct_p35_24_84_4r
theorem ct_p35_24_84_4_k : checkOneKTree (35) (143) 24 84 0x1201001208048041000000 0x1000000000000001000000 0x304a0190c32586024c908964000000 72 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) true t_p35_24_84_4 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1001000000000001000000) (Pc2 := 0x1001001208048001000000) (r2 := 0x30420190c32486024c908964000000) (m2 := 0) (c2 := []) (r3 := 0x20020190c32486024c908004000000) (m3 := 0x200200000000000000000004000000) (c3 := [(0x200200000000000000000004000000,0)]) rfl rfl rfl ct_p35_24_84_4
def t_p35_24_84_5 : CertTree := (B 0x615b58554c49484643 51 (B 0x6a6764 39 (B 0x948885827c73706d 30 (P 0x978a87) (B 0x8745 42 (P 0x72) (P 0x66))) (B 0 42 (P 0xa397888582817c73706d) (B 0x7c 60 (P 0x9788858173bea8a5827f) (B 0x6957 30 (P 0x827e706d6c6651) (P 0x6faf8778706d45))))) (B 0 57 (B 0x6a67645e 42 (P 0x978e888584827c73706d66) (B 0x8266 39 (P 0x8885817e7c72706d) (B 0x817c 30 (P 0x7e7573727051) (P 0x5a45)))) (B 0 42 (B 0x7666 30 (B 0x8a 60 (P 0x7f73726cb2a58275696057) (P 0x827f6f6c696357)) (B 0x5e45 72 (P 0x736d6a696764514b) (B 0x514b 39 (P 0x6d6c675d5a4e) (P 0x6cc1887f726d6a67)))) (B 0x66 60 (B 0xb8827f69 30 (B 0x8a 72 (P 0xbebbb7ab877b706051) (P 0x7e7b72a5876a6454514b)) (P 0xa2a0978a706a5e45)) (B 0x827f57 39 (P 0xa9a8a39188857c767063) (B 0x856c 30 (P 0x7e7bab757372706d) (P 0x84787572706a5e45)))))))
theorem ct_p35_24_84_5 : checkOneKTree (35) (143) 24 84 0x1201001208048041000000 0x1000000000000001000000 0x304a0190c32586024c908964000000 81 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) true t_p35_24_84_5 = true := by rfl
def hp1Cert_p35_24_84 : List CertTree := [t_p35_24_84_0,t_p35_24_84_1,t_p35_24_84_2,t_p35_24_84_3,t_p35_24_84_4,t_p35_24_84_5]

theorem checkHp1_p35_24_84 : checkKAll (35) (143) 24 84 (Nat.land 0x1201001208048041008201 (rangeMask 24 84)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_24_84 = true := by
  have hPc : (Nat.land 0x1201001208048041008201 (rangeMask 24 84)) = 0x1201001208048041000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) = 0x1000000000000001000000 := by rfl
  have hRem : (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (35))))) = 0x304a0190c32586024c908964000000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p35_24_84
  refine checkKAll_of_dirs (cs1 := [t_p35_24_84_3,t_p35_24_84_4,t_p35_24_84_5]) (aBits := [30,39,42,51]) (bBits := [57,60,72,81]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_p35_24_84_0 ?_; refine checkKDirList_cons_tree ct_p35_24_84_1 ?_; refine checkKDirList_cons_tree ct_p35_24_84_2 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p35_24_84_3 ?_; refine checkKDirList_cons_tree ct_p35_24_84_4_k ?_; refine checkKDirList_cons_tree ct_p35_24_84_5 ?_; rfl

def hp0Cert_p35_24 : List (List CertTree) := [hp1Cert_p35_24_30,hp1Cert_p35_24_39,hp1Cert_p35_24_42,hp1Cert_p35_24_51,hp1Cert_p35_24_57,hp1Cert_p35_24_60,hp1Cert_p35_24_72,hp1Cert_p35_24_81,hp1Cert_p35_24_84]

theorem checkHp0_p35_24 : checkHp0Cert (35) 0x1201001208048041008201 24 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [30,39,42,51,57,60,72,81,84] hp0Cert_p35_24 = true := by
  unfold hp0Cert_p35_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_24_84 ?_
  rfl

def hp1Cert_p35_30_42 : List CertTree :=
[(X 0xaca975a39a918a888785827f78736f6a676463605e57 LeafCert.inExtraK0)]

theorem checkHp1_p35_30_42 : checkKAll (35) (107) 30 42 (Nat.land 0x1201001208048041008201 (rangeMask 30 42)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 42)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_30_42 = true := by rfl

def hp1Cert_p35_30_51 : List CertTree :=
[(P 0x87817f7c7b7875735d5b)]

theorem checkHp1_p35_30_51 : checkKAll (35) (116) 30 51 (Nat.land 0x1201001208048041008201 (rangeMask 30 51)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 51)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 51)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_30_51 = true := by rfl

def hp1Cert_p35_30_57 : List CertTree :=
[(B 0xa99a8a888784827f7c7876736d6a645b57554f 42 (P 0x665d) D),(P 0x888482817f7e787673706c6a69676664636054),(B 0x8a8887827f7673706d6a675b554f4c 42 (P 0x75c4afaca6a39d9a97848154) D)]

theorem checkHp1_p35_30_57 : checkKAll (35) (122) 30 57 (Nat.land 0x1201001208048041008201 (rangeMask 30 57)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 57)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_30_57 = true := by rfl

def hp1Cert_p35_30_60 : List CertTree :=
[(B 0x88857c78767372706d6a6964 42 (P 0x66) (P 0x816f6c)),(P 0x8784827e78767573),(B 0xa09d88857f7c767372706d6a6964 42 (P 0x66) (K 0)),(B 0xa276706d6a676460 51 (P 0x9794918a888785827f) (P 0x9794918a889390877869))]

theorem checkHp1_p35_30_60 : checkKAll (35) (125) 30 60 (Nat.land 0x1201001208048041008201 (rangeMask 30 60)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 60)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_30_60 = true := by rfl

def hp1Cert_p35_30_72 : List CertTree :=
[(B 0x7c6d6a67645e5b 57 (P 0x8a888784827f767360) (B 0xa3979385736c60 42 (B 0x84 60 (B 0 51 (K 0) (P 0x81)) (P 0x6f)) (P 0x8a84))),(P 0x7ba6a28a847f7c76706a696764635e),(B 0x7b726d6a69676463 42 (P 0x786f) D),(B 0x76706d6a696764635e 57 (B 0x84827f7b60 51 D (X 0x72 LeafCert.inExtraK0)) (P 0x817f7b736f6c60))]

theorem checkHp1_p35_30_72 : checkKAll (35) (137) 30 72 (Nat.land 0x1201001208048041008201 (rangeMask 30 72)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 72)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_30_72 = true := by rfl

def hp1Cert_p35_30_81 : List CertTree :=
[(B 0x6d6c64 42 (P 0x66) (P 0x847e7c6a67)),(B 0x615e5754 57 (B 0x827eb2ab8a76726f676660 39 D (P 0x7b73)) (P 0x8478b28a7e76726f665d)),(B 0x7064615e5b 39 (P 0x8884817f736f6d6c6a) (B 0xab968d8a87817c736f6d 57 (P 0x5d) (K 0))),(B 0x7b6d6c64 57 (P 0x7e78726a) (B 0x736aae7e 42 (P 0x66) (B 0 60 (B 0x81 51 (P 0x6f) (X 0 LeafCert.inExtraK0)) D)))]

theorem checkHp1_p35_30_81 : checkKAll (35) (146) 30 81 (Nat.land 0x1201001208048041008201 (rangeMask 30 81)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 81)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_30_81 = true := by rfl

def hp1Cert_p35_30_84 : List CertTree :=
[(B 0x6463605e5b 60 (B 0x8a6d6967 42 (P 0x76736a) (P 0x7b76)) (B 0xa281ab8a69 51 (P 0x726d) (P 0xa89a7c72))),(B 0x5e5b585754 60 (P 0x9a97948a7c706964635d) (P 0x8e8a857f7670ae827e786a6964635d)),(B 0xac72706d615e5b 42 (P 0x7ba688857f6c6a67) (P 0x66)),(B 0x6f6d69 42 (P 0x7c7673706a) (P 0x7573706a)),(B 0x5e5b585754 60 (B 0x7c706964635d 51 (P 0x665a) (P 0x76756f6d5a)) (B 0xa6a08478726a6964635d 51 (P 0x6c5a) (P 0x9f8570))),(B 0x5754514b 60 (B 0x7875726f6c63bbb569 39 D (P 0x93918e8a7b)) (B 0 39 (B 0xb764615b5a58 42 (B 0xab8a846d 57 (P 0x7f7c73) (P 0xa37f6f)) (P 0x8a846a)) (B 0x5a 72 (B 0xb76d6461605b58 57 (P 0x73706c6a67) (P 0xaeaba5a2876c)) (B 0x6360 42 (P 0x968584817b7875726f6c5d5b58) (B 0x70b784817b5b58 51 (P 0x6461) (P 0x7f78756f6d6c61))))))]

theorem checkHp1_p35_30_84 : checkKAll (35) (149) 30 84 (Nat.land 0x1201001208048041008201 (rangeMask 30 84)) (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 84)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 30) (Nat.shiftLeft 1 84)) (35))))) (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) hp1Cert_p35_30_84 = true := by rfl

def hp0Cert_p35_30 : List (List CertTree) := [hp1Cert_p35_30_42,hp1Cert_p35_30_51,hp1Cert_p35_30_57,hp1Cert_p35_30_60,hp1Cert_p35_30_72,hp1Cert_p35_30_81,hp1Cert_p35_30_84]

theorem checkHp0_p35_30 : checkHp0Cert (35) 0x1201001208048041008201 30 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [39,42,51,57,60,72,81,84] hp0Cert_p35_30 = true := by
  unfold hp0Cert_p35_30
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_30_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_30_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_30_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_30_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_30_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_30_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p35_30_84 ?_
  rfl

def hp0Cert_p35_39 : List (List CertTree) :=
[[],[(P 0x8a88878584827f7c7b7875736c6a6967)],[(B 0x849a938a8576736d6a675e5855 51 (X 0xb2a987817c78696054 (LeafCert.neitherK0 [(26,[(-19,1),(-4,-1)])])) (X 0xa6887e7c75726966605a (LeafCert.inExtraNotLoss 0 1 [(-13,-1)])))],[(P 0x9796948a8785827b767372706d696760),(B 0x7c73675b58 42 (X 0x9a918a878582 (LeafCert.neitherK0 [(105,[(-28,1),(-22,-1),(-19,-2),(-16,3),(-13,-3),(-10,3),(-7,-2),(6,1)]),(96,[(-31,-1),(-28,1),(-19,1),(-13,2),(-10,-2)]),(87,[(-25,-4),(-22,1),(-19,7),(-16,3),(-13,1),(-10,-2),(-7,-1),(-4,1)]),(47,[(-25,2),(-22,-1),(-19,-4),(-16,-1),(-13,-1),(-10,2)]),(35,[(-25,-1),(-22,1),(-19,2),(-16,1),(-10,-1)]),(32,[(-19,1)]),(29,[(-22,1)]),(17,[(-25,-1)]),(54,[(-16,2),(-7,-1)]),(44,[(-16,1)])])) (P 0x8784827e7b7675726f696663605d)),(B 0x978784a9999694938a857b7673706d60 51 (P 0x756f) (P 0x6963))],[(B 0x8a6d6a64555452 57 (B 0xa993857b76756760 60 (P 0x7e7c7369) (P 0x725d)) (B 0x766cae85827b7560 60 (P 0x5d) (B 0x8884817f7e73 51 D (K 0)))),(B 0xa2857c7b766d6764605e 51 (P 0x756963) D),(B 0xa28a827f7c6d6a6967645b 57 (P 0x5d) (P 0x84817e7b6f6c60))],[(P 0x7c767370),(P 0x7672706d),(P 0x88847f7c76736d6a696764)],[(B 0x84817e7b75726f6c6663605e 57 (P 0x6a) (P 0x826a)),(B 0 42 (P 0x75) (P 0x75)),(P 0x7b72),(B 0 42 (P 0x75) (P 0x75)),(P 0x61605e)]]

theorem checkHp0_p35_39 : checkHp0Cert (35) 0x1201001208048041008201 39 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [42,51,57,60,72,81,84] hp0Cert_p35_39 = true := by rfl

def hp0Cert_p35_42 : List (List CertTree) :=
[[],[(P 0x8582817f7e7876696766)],[(P 0x88878482817e78767563)],[(B 0x736a67b172706d6663605d5a 57 (P 0x827f7b76756c) (P 0x849d94857b756c)),(B 0x847c78757069666463 57 (P 0x73726f6c6a6760) (P 0x8887817b76726f6c6760))],[(P 0x6d6966635d5b5a),(B 0x726f6a696663 51 (P 0x787670) (P 0x919088877667)),(P 0xb1a584827e7c76726f696663),(P 0x6d6966635d5b5a)],[(P 0x7c7670),(B 0x8a7b6f6c66 60 (P 0x76706d6a63) (P 0x8173706d6a)),(P 0x7b787573706f6d6c),(P 0x8e8a88827f7c757372706a6766645e),(B 0x5e5857 51 (B 0x7f7c76706d6a67615b 72 (P 0xa090885d) (P 0x948a8785665d)) (P 0x908784817e7b75726f6c696661605d5a))]]

theorem checkHp0_p35_42 : checkHp0Cert (35) 0x1201001208048041008201 42 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [51,57,60,72,81,84] hp0Cert_p35_42 = true := by rfl

def hp0Cert_p35_51 : List (List CertTree) :=
[[(P 0x908887847573726f6c6967666463615e)],[(P 0x827f),(P 0x6463)],[(P 0x827f76),(K 0x8884817f76757372706a696664)],[(B 0x7c756c66 60 (P 0x97938e8d8a857f6d64) (P 0x827ea38884817f6f6d64)),(B 0x978785827f7c7876756d6c66 72 D (K 0)),(P 0x817e7b7876757372706f6c),(P 0x827f7c73)]]

theorem checkHp0_p35_51 : checkHp0Cert (35) 0x1201001208048041008201 51 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [57,60,72,81,84] hp0Cert_p35_51 = true := by rfl

def hp0Cert_p35_57 : List (List CertTree) :=
[[],[(P 0x948a88878584827f787573726f6a6764)],[(P 0x85827f)],[(P 0x9a8a887f7c75726f6d6c),(P 0x8e8a888582817f7c7673),(P 0x8a8887827f7c726f6d6c)]]

theorem checkHp0_p35_57 : checkHp0Cert (35) 0x1201001208048041008201 57 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [60,72,81,84] hp0Cert_p35_57 = true := by rfl

def hp0Cert_p35_60 : List (List CertTree) :=
[[],[(P 0x7b6d6c)],[(P 0x85827f7c7875)]]

theorem checkHp0_p35_60 : checkHp0Cert (35) 0x1201001208048041008201 60 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [72,81,84] hp0Cert_p35_60 = true := by rfl

def hp0Cert_p35_72 : List (List CertTree) :=
[[(P 0x888785817e7c7b7675)]]

theorem checkHp0_p35_72 : checkHp0Cert (35) 0x1201001208048041008201 72 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [81,84] hp0Cert_p35_72 = true := by rfl

def hp0Cert_p35_81 : List (List CertTree) :=
[[]]

theorem checkHp0_p35_81 : checkHp0Cert (35) 0x1201001208048041008201 81 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [84] hp0Cert_p35_81 = true := by rfl

def hp0Cert_p35_84 : List (List CertTree) :=
[]

theorem checkHp0_p35_84 : checkHp0Cert (35) 0x1201001208048041008201 84 (inExtraK0 (35)) (inExtra (35)) (inLoss (35)) [] hp0Cert_p35_84 = true := by rfl

def hp1Cert_p36_11_15 : List CertTree :=
[]

theorem checkHp1_p36_11_15 : checkKAll (36) (62) 11 15 (Nat.land 0x30480180c10086020c800 (rangeMask 11 15)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_15 = true := by rfl

def hp1Cert_p36_11_21 : List CertTree :=
[(B 0x8873726d 15 (P 0x85) D),(P 0x8978)]

theorem checkHp1_p36_11_21 : checkKAll (36) (68) 11 21 (Nat.land 0x30480180c10086020c800 (rangeMask 11 21)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 21)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 21)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_21 = true := by rfl

def hp1Cert_p36_11_29 : List CertTree :=
[(B 0x83817a787264 15 (P 0x8062) D),(P 0x88817f7c7b7a7672)]

theorem checkHp1_p36_11_29 : checkKAll (36) (76) 11 29 (Nat.land 0x30480180c10086020c800 (rangeMask 11 29)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 29)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_29 = true := by rfl

def hp1Cert_p36_11_30 : List CertTree :=
[(B 0x85827c7b 15 D D),(B 0x817c7b74716d6c 14 D (P 0x8785))]

theorem checkHp1_p36_11_30 : checkKAll (36) (77) 11 30 (Nat.land 0x30480180c10086020c800 (rangeMask 11 30)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 30)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 30)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_30 = true := by rfl

def hp1Cert_p36_11_35 : List CertTree :=
[(B 0x89837d74726763 15 (P 0x5f5c) D),(P 0x83827d7473726f)]

theorem checkHp1_p36_11_35 : checkKAll (36) (82) 11 35 (Nat.land 0x30480180c10086020c800 (rangeMask 11 35)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_35 = true := by rfl

def hp1Cert_p36_11_44 : List CertTree :=
[(B 0x726f6d64 15 (P 0x8e8a896b) D),(B 0xa98a8381726f6a66 21 (P 0x77) (P 0x71))]

theorem checkHp1_p36_11_44 : checkKAll (36) (91) 11 44 (Nat.land 0x30480180c10086020c800 (rangeMask 11 44)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 44)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_44 = true := by rfl

def hp1Cert_p36_11_50 : List CertTree :=
[(B 0x8a8983726f6e6665646160 21 (P 0x7e7771) (P 0x848071))]

theorem checkHp1_p36_11_50 : checkKAll (36) (97) 11 50 (Nat.land 0x30480180c10086020c800 (rangeMask 11 50)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_50 = true := by rfl

def hp1Cert_p36_11_51 : List CertTree :=
[]

theorem checkHp1_p36_11_51 : checkKAll (36) (98) 11 51 (Nat.land 0x30480180c10086020c800 (rangeMask 11 51)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 51)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_51 = true := by rfl

def hp1Cert_p36_11_59 : List CertTree :=
[(B 0x6f 15 (B 0xb58a858072666564605f5c 21 (P 0x68) (P 0x62)) D),(B 0x8a81726f66605f5e 21 (P 0x68) (P 0x62))]

theorem checkHp1_p36_11_59 : checkKAll (36) (106) 11 59 (Nat.land 0x30480180c10086020c800 (rangeMask 11 59)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 59)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_59 = true := by rfl

def hp1Cert_p36_11_60 : List CertTree :=
[(B 0x5a55544e4c 29 (P 0x7a7875726f696663616051) (B 0x5e 21 (P 0xab8ab5a5a4867768665d5349) (B 0x6149 51 (P 0x7f7eb6a09a846d696664635d5b48) (B 0x817269666463 30 (P 0x85a9a1827e7b7a5d) (B 0x7e756d5d 15 (P 0x84605b43) (B 0x8a898076 35 (P 0x6f58) (P 0xb6857357))))))),(B 0x6d6664605f5e5d 30 (P 0x7e7a766f6967) (P 0x8a847ca485)),(P 0x6b666564534e4c4b),(P 0x9e9a848172716d696663605e),(P 0x7b757473726d696564605e5d5b5a),(P 0x8887767573726d6a696764605e5d5b5a58),(P 0x9e9586836d6b),(B 0x66655a4e4c4b 30 (P 0x746d6a64) (P 0x84807e7d7c7a75645d52)),(B 0x665e5d 30 (P 0xafad897e7a7675) (B 0x89 35 (P 0xaba295857e7876727060) (B 0xad9e988a856f 29 (P 0x9a847a) (B 0x726d 44 (P 0x6b) (P 0x887f))))),(B 0x77665d 44 (P 0x71706f67) (B 0x67 35 (P 0x7170b88a746f) (B 0x8a6f 15 (P 0x817669655f5c) (B 0x70655e5c 51 (P 0x8980) (P 0x86ad8960)))))]

theorem checkHp1_p36_11_60 : checkKAll (36) (107) 11 60 (Nat.land 0x30480180c10086020c800 (rangeMask 11 60)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 60)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_60 = true := by rfl

def hp1Cert_p36_11_71 : List CertTree :=
[(B 0x59543a 29 (P 0x64635b585746) (B 0 15 (B 0x85726f666355525038 21 (P 0x81807f77716862) (P 0x56)) (B 0x50 60 (B 0xca8a897d765a574e3f 21 (P 0x5c3e) (P 0xa3988583807c787574686349)) D))),(B 0x72666059555251 21 (B 0x9786807771686256 50 D (P 0x7e61)) (P 0x848380716f646256)),(B 0x77 60 (P 0x69) D),(B 0x9e896bbea2a1a0938a7d685a5957504c4b43 44 (P 0x4f) (B 0x91888773696055 30 (B 0x47 29 (P 0x46) (B 0 50 D (B 0 51 (P 0x48) (B 0 59 (P 0x40) (X 0 LeafCert.inExtraK0))))) (P 0x6547)))]

theorem checkHp1_p36_11_71 : checkKAll (36) (118) 11 71 (Nat.land 0x30480180c10086020c800 (rangeMask 11 71)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_71 = true := by rfl

def hp1Cert_p36_11_74 : List CertTree :=
[(B 0x6855543d37 51 (P 0x776d6564c0b860c7c46663594d48) (B 0x726348 15 (P 0x84807c6d66645e5652504f4d35) (B 0x4d 60 (B 0x8a5a4e3f 30 (P 0x7b7a75645f5d5c44) (P 0xb489847a755d44)) D))),(B 0x6651 14 (P 0x846f68635952504f) (P 0x8a7ca481776d685f5652504f)),(B 0xa486776b67666261605c5857 60 (P 0x5a) D),(B 0x564e4d 14 (P 0xa39885838078b3a2a1a08a897d685a57544c4942) (B 0x8677685a4c4b42 30 (P 0xb4aba97b756e655d44) (P 0x9c9a938a847565625d44))),(B 0x683d37 15 (P 0x84836f66646059555251504f4d35) (B 0x4d 60 (B 0xca8a5a574e3f 44 (B 0x85837872c0b6b4a2a1a07d6b554f 30 (B 0x70 21 D (B 0 29 (P 0x43) (B 0 50 D (B 0 51 (P 0x48) (B 0 59 (P 0x40) (X 0 LeafCert.inExtraK0)))))) (P 0x44)) (P 0x7d7a786564c5c4bdb0afa77b554f)) D))]

theorem checkHp1_p36_11_74 : checkKAll (36) (121) 11 74 (Nat.land 0x30480180c10086020c800 (rangeMask 11 74)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 74)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_74 = true := by rfl

def hp1Cert_p36_11_80 : List CertTree :=
[(B 0x6f635a5148463f 51 (P 0xab89868175726766623e) (B 0x817266 60 (P 0x5d4e) (B 0x8378 15 (P 0x4d3e) D))),(B 0x66625148463f 30 (P 0x7ebfaf896c504d) (P 0x7271b6af897b5f)),(B 0x7572555150 60 (P 0x7f706f6d6662605d4e) D),(P 0x757473726e6d625f),(P 0x71706f6d676662),(B 0x5552515049484746 60 (P 0x7a76756f67666462605d574e) D),(B 0xa57567666257 60 (P 0x6f6a60) D)]

theorem checkHp1_p36_11_80 : checkKAll (36) (127) 11 80 (Nat.land 0x30480180c10086020c800 (rangeMask 11 80)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_80 = true := by rfl

def hp1Cert_p36_11_81 : List CertTree :=
[(B 0x6f6763585451 30 (P 0x7b756e) (B 0x755b 15 (P 0x504c) (B 0x4c 60 (P 0x6160) D))),(P 0x50),(P 0x5c5854),(B 0x7563615a585451 60 (P 0x7e72666052) D),(P 0x75726e6361),(P 0x6e67666361605a5854),(P 0x847675726a686361605854),(P 0x565451),(B 0x5451 15 (P 0x4d) (B 0x50 60 D D))]

theorem checkHp1_p36_11_81 : checkKAll (36) (128) 11 81 (Nat.land 0x30480180c10086020c800 (rangeMask 11 81)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_11_81 = true := by rfl

def hp0Cert_p36_11 : List (List CertTree) := [hp1Cert_p36_11_15,hp1Cert_p36_11_21,hp1Cert_p36_11_29,hp1Cert_p36_11_30,hp1Cert_p36_11_35,hp1Cert_p36_11_44,hp1Cert_p36_11_50,hp1Cert_p36_11_51,hp1Cert_p36_11_59,hp1Cert_p36_11_60,hp1Cert_p36_11_71,hp1Cert_p36_11_74,hp1Cert_p36_11_80,hp1Cert_p36_11_81]

theorem checkHp0_p36_11 : checkHp0Cert (36) 0x30480180c10086020c800 11 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [14,15,21,29,30,35,44,50,51,59,60,71,74,80,81] hp0Cert_p36_11 = true := by
  unfold hp0Cert_p36_11
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_11_81 ?_
  rfl

def hp1Cert_p36_14_15 : List CertTree :=
[]

theorem checkHp1_p36_14_15 : checkKAll (36) (65) 14 15 (Nat.land 0x30480180c10086020c800 (rangeMask 14 15)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 15)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_15 = true := by rfl

def hp1Cert_p36_14_21 : List CertTree :=
[(P 0x6b)]

theorem checkHp1_p36_14_21 : checkKAll (36) (71) 14 21 (Nat.land 0x30480180c10086020c800 (rangeMask 14 21)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 21)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 21)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_21 = true := by rfl

def hp1Cert_p36_14_29 : List CertTree :=
[]

theorem checkHp1_p36_14_29 : checkKAll (36) (79) 14 29 (Nat.land 0x30480180c10086020c800 (rangeMask 14 29)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 29)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_29 = true := by rfl

def hp1Cert_p36_14_30 : List CertTree :=
[(P 0x8382817e)]

theorem checkHp1_p36_14_30 : checkKAll (36) (80) 14 30 (Nat.land 0x30480180c10086020c800 (rangeMask 14 30)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 30)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 30)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_30 = true := by rfl

def hp1Cert_p36_14_35 : List CertTree :=
[]

theorem checkHp1_p36_14_35 : checkKAll (36) (85) 14 35 (Nat.land 0x30480180c10086020c800 (rangeMask 14 35)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 35)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_35 = true := by rfl

def hp1Cert_p36_14_44 : List CertTree :=
[(P 0x88847572706d)]

theorem checkHp1_p36_14_44 : checkKAll (36) (94) 14 44 (Nat.land 0x30480180c10086020c800 (rangeMask 14 44)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 44)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_44 = true := by rfl

def hp1Cert_p36_14_51 : List CertTree :=
[]

theorem checkHp1_p36_14_51 : checkKAll (36) (101) 14 51 (Nat.land 0x30480180c10086020c800 (rangeMask 14 51)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 51)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_51 = true := by rfl

def hp1Cert_p36_14_59 : List CertTree :=
[(B 0x898075726d69656463615f5e 21 (P 0x68) (P 0x62))]

theorem checkHp1_p36_14_59 : checkKAll (36) (109) 14 59 (Nat.land 0x30480180c10086020c800 (rangeMask 14 59)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 59)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_59 = true := by rfl

def hp1Cert_p36_14_60 : List CertTree :=
[(P 0xab8975726c65646362605e5d5c),(P 0x7f777368),(P 0x75),(P 0x7e7a75726c6a696463605e5d5a5554),(B 0xa6a29e918a827e73726c696463615e5d5a 15 D (B 0 30 D (K 0))),(P 0xa69e8782807e75726c6a69676463605e5d5a5554),(P 0x8570b28476756d6c),(B 0x8577746c6564605e5d5c 21 (P 0x86706261) (P 0x96897161))]

theorem checkHp1_p36_14_60 : checkKAll (36) (110) 14 60 (Nat.land 0x30480180c10086020c800 (rangeMask 14 60)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 60)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_60 = true := by rfl

def hp1Cert_p36_14_71 : List CertTree :=
[(B 0xa275726359555452 21 (P 0x81807771686256) (P 0x878382807f7370626156)),(B 0x7768 51 (P 0x866a69) (P 0x8675)),(P 0x8a7e7d7b766c685d5a595754504f4e4c48)]

theorem checkHp1_p36_14_71 : checkKAll (36) (121) 14 71 (Nat.land 0x30480180c10086020c800 (rangeMask 14 71)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 71)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_71 = true := by rfl

def hp1Cert_p36_14_74 : List CertTree :=
[(B 0x75726354 71 (P 0xc7857459555250) (B 0x645f5e565552504f 60 (B 0x895a 35 (P 0x6f) (B 0xa57e 29 D (P 0x7a69))) (P 0x89695a))),(B 0xacaba5867763625b5a 60 (P 0x6c5d) D),(B 0x776c6865645e5d5a5655544f4e4d4c 29 (P 0x7151) (B 0 30 (P 0x80ac877f7e7a78755c44) (B 0x9e7a6244 44 (P 0x806a6952) (B 0x6952 59 (P 0x716a) (B 0x716a 51 D (B 0 35 (K 0x5b49) (K 0x5b49))))))),(B 0x68544d403a 60 (P 0x827e7d7b756c5d5a5742) D)]

theorem checkHp1_p36_14_74 : checkKAll (36) (124) 14 74 (Nat.land 0x30480180c10086020c800 (rangeMask 14 74)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 74)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_74 = true := by rfl

def hp1Cert_p36_14_80 : List CertTree :=
[(P 0x8677766b63615f),(P 0x706b67635f5c5b5a5554504f4c4b47),(P 0x787473656463625f5e),(P 0x6b),(B 0x857c7473635f5e5a5452504f4b4746423e 29 (P 0x7064625b4c43) (P 0x886d645c58554c43)),(B 0x635a544d4b4642403e 60 (P 0x48) D)]

theorem checkHp1_p36_14_80 : checkKAll (36) (130) 14 80 (Nat.land 0x30480180c10086020c800 (rangeMask 14 80)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 80)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_80 = true := by rfl

def hp1Cert_p36_14_81 : List CertTree :=
[(P 0x6a65564d),(B 0x77756f6261 29 (B 0x6d63 60 (P 0x7f70) (P 0x7f70)) (P 0x7863)),(B 0xb884756f5a5754514f 21 (P 0x77) (B 0 15 (P 0x7f726b5b55) (B 0x55 60 (B 0x7a 35 (P 0x7869) (P 0x82787669)) D))),(P 0x7e7a6f6e635e),(P 0x8564bbad9e8a89826361),(P 0xac88868381806f6d6763615e),(P 0xac88868381806f6d6763615e),(P 0x78776f63),(P 0x827e786f6c6361),(B 0x63b875bf7b59544f 21 (P 0x84746d6862) (P 0x847c74726d68)),(P 0x8677756f6261),(B 0x756f5f5754504f 60 (P 0x8361) D)]

theorem checkHp1_p36_14_81 : checkKAll (36) (131) 14 81 (Nat.land 0x30480180c10086020c800 (rangeMask 14 81)) (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 14) (Nat.shiftLeft 1 81)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_14_81 = true := by rfl

def hp0Cert_p36_14 : List (List CertTree) := [hp1Cert_p36_14_15,hp1Cert_p36_14_21,hp1Cert_p36_14_29,hp1Cert_p36_14_30,hp1Cert_p36_14_35,hp1Cert_p36_14_44,hp1Cert_p36_14_51,hp1Cert_p36_14_59,hp1Cert_p36_14_60,hp1Cert_p36_14_71,hp1Cert_p36_14_74,hp1Cert_p36_14_80,hp1Cert_p36_14_81]

theorem checkHp0_p36_14 : checkHp0Cert (36) 0x30480180c10086020c800 14 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [15,21,29,30,35,44,50,51,59,60,71,74,80,81] hp0Cert_p36_14 = true := by
  unfold hp0Cert_p36_14
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_44 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_14_81 ?_
  rfl

def hp1Cert_p36_15_29 : List CertTree :=
[(P 0x827e7d)]

theorem checkHp1_p36_15_29 : checkKAll (36) (80) 15 29 (Nat.land 0x30480180c10086020c800 (rangeMask 15 29)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_29 = true := by rfl

def hp1Cert_p36_15_35 : List CertTree :=
[(P 0x7271706b69676462),(P 0x7271706b69676462),(P 0x7573)]

theorem checkHp1_p36_15_35 : checkKAll (36) (86) 15 35 (Nat.land 0x30480180c10086020c800 (rangeMask 15 35)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_35 = true := by rfl

def hp1Cert_p36_15_44 : List CertTree :=
[(P 0x817c7a777671),(P 0x887c7a76747371),(P 0x7e7c7a76747371),(P 0x837e7d7c7674736f6d67)]

theorem checkHp1_p36_15_44 : checkKAll (36) (95) 15 44 (Nat.land 0x30480180c10086020c800 (rangeMask 15 44)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_44 = true := by rfl

def hp1Cert_p36_15_50 : List CertTree :=
[(P 0xb5a6a18a8987848381807d77716e6b65625f5c5855),(P 0x8984817a7876716e),(P 0x7876706e696765605f5c),(P 0x7876706e696765605f5c),(P 0x9889878281807c7671706e6b676562615f5e5c5855)]

theorem checkHp1_p36_15_50 : checkKAll (36) (101) 15 50 (Nat.land 0x30480180c10086020c800 (rangeMask 15 50)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_50 = true := by rfl

def hp1Cert_p36_15_59 : List CertTree :=
[(B 0xa1868584807c7a716d6b68625f5e5c56504f 44 (P 0x70) (P 0x8170)),(P 0x807a787776736d),(P 0x78777674706d6b696562615f5e5c),(P 0x767473),(P 0x78777674706d6b696562615f5e5c),(P 0x958986858077766e6d66625f5e5c585553504f)]

theorem checkHp1_p36_15_59 : checkKAll (36) (110) 15 59 (Nat.land 0x30480180c10086020c800 (rangeMask 15 59)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 59)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_59 = true := by rfl

def hp1Cert_p36_15_60 : List CertTree :=
[(P 0x706f6c6b),(P 0x807a7372716c),(P 0x76),(P 0x747371),(P 0x7e7a73716c),(P 0x84807d76716e6c),(B 0x776c64605f5d 21 (P 0x706f6b6a6961) (B 0x8684807662 29 (B 0x7a69 30 D (P 0x6a)) (P 0x8769)))]

theorem checkHp1_p36_15_60 : checkKAll (36) (111) 15 60 (Nat.land 0x30480180c10086020c800 (rangeMask 15 60)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 60)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_60 = true := by rfl

def hp1Cert_p36_15_71 : List CertTree :=
[(B 0x776862595655504d403e 30 (P 0x83807d7a756b5f5c46) (B 0x8a7b75715f 50 (P 0x7e7a767473665c) (B 0x80a2a07e4c 59 (P 0x837cb5876a43) (P 0x7d64615e5c49)))),(P 0x7a72716a6864636261),(P 0x7e756d6c6b68625f5c5b595655),(P 0x71706d54),(P 0x746f6d6b6a686564625a595855504f4d),(B 0xa69b958a87868483807d777468625c595655504f47 30 D (P 0x7c5f)),(P 0x7d7674716f6864626160)]

theorem checkHp1_p36_15_71 : checkKAll (36) (122) 15 71 (Nat.land 0x30480180c10086020c800 (rangeMask 15 71)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_71 = true := by rfl

def hp1Cert_p36_15_74 : List CertTree :=
[(B 0xa59c7c776b65625f5e5c565553 59 (P 0x818061) (B 0x8661 44 (P 0x69) (P 0x8170))),(P 0x807a787672716968645f5e),(P 0x807776716b68615f5e5c),(P 0xa294857d77767168),(P 0x706b),(P 0x7671706f68),(P 0x807776716b68615f5e5c),(B 0x847776716968645f5e 44 (B 0x786b 30 D (P 0x6a)) (P 0x8078)),(B 0x68595550 30 (P 0x7d7b7a77716b655f5c56) (B 0xc48a5f 21 (P 0x7d7774716b6453) (B 0x71646156 50 (P 0x85827065) (P 0x8583807f77747365))))]

theorem checkHp1_p36_15_74 : checkKAll (36) (125) 15 74 (Nat.land 0x30480180c10086020c800 (rangeMask 15 74)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_74 = true := by rfl

def hp1Cert_p36_15_80 : List CertTree :=
[(B 0xa57765625f5c56504d 29 (P 0x6b6a636151) (B 0xb5ab8a7d7c 59 (P 0x816a) (P 0x7a6a))),(P 0x7f78c0bbb28173726d6963625f5e5a58555150),(B 0xbe7b7562504d 59 (P 0x76a69f9e9c8986817463) (B 0x74 21 (P 0x81716b65615652) (B 0xbb89564c 50 (B 0x6e 60 (B 0x7a6a 35 (X 0x7d76 (LeafCert.inExtraNotLoss 0x200000008001000800000020004000 3 [(-36,4),(-21,-1),(-8,-5),(7,1)])) (P 0x7d78694b)) (B 0x80ac887a5a 35 (P 0x8a877d7869) (P 0x7876))) (B 0xb7a5806e6b6a5c55 35 (B 0x8a78 60 (P 0x5a) (P 0x4b)) (B 0x78 60 (P 0x7d7369) (P 0x767364)))))),(P 0x857e78766f6b69),(P 0x6b5a58),(P 0x817c77746d63625f585350),(P 0x998a847f7e786f69),(B 0xc66259 21 (P 0x84837d7b74716b685f5e564d) (B 0xbe84837b74685649 30 D (B 0xc1b2896d5f4d 59 (P 0x53) (P 0xa0807c)))),(B 0xbba58677706b6261584f4d 30 (P 0xb78576) (P 0x85765f))]

theorem checkHp1_p36_15_80 : checkKAll (36) (131) 15 80 (Nat.land 0x30480180c10086020c800 (rangeMask 15 80)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_80 = true := by rfl

def hp1Cert_p36_15_81 : List CertTree :=
[]

theorem checkHp1_p36_15_81 : checkKAll (36) (132) 15 81 (Nat.land 0x30480180c10086020c800 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (132) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (36))))) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) hp1Cert_p36_15_81 = true := by rfl

def hp0Cert_p36_15 : List (List CertTree) := [hp1Cert_p36_15_29,hp1Cert_p36_15_35,hp1Cert_p36_15_44,hp1Cert_p36_15_50,hp1Cert_p36_15_59,hp1Cert_p36_15_60,hp1Cert_p36_15_71,hp1Cert_p36_15_74,hp1Cert_p36_15_80,hp1Cert_p36_15_81]

theorem checkHp0_p36_15 : checkHp0Cert (36) 0x30480180c10086020c800 15 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [21,29,30,35,44,50,51,59,60,71,74,80,81] hp0Cert_p36_15 = true := by
  unfold hp0Cert_p36_15
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_29 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_50 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p36_15_81 ?_
  rfl

def hp0Cert_p36_21 : List (List CertTree) :=
[[(P 0x747371706f6c6a),(P 0x7271706f6c),(P 0x787771706c6a68),(B 0x8671706f6c686261605d 35 (B 0x736a69 29 D (B 0 30 D (B 0 50 (P 0x7a) (P 0x89)))) (P 0x817e69))],[(P 0x7877),(P 0x8a7b7a77716e68656462615c),(P 0x7f7e73)],[(B 0x84ab8778777269636261 60 (P 0x6c) D),(B 0x96897a7775746e6b6564625f5e5c5653 59 (P 0x61) (P 0x7e61)),(P 0x7c),(P 0x6f6e6b666562),(B 0x8681776b625e5c5856524f4d 35 (B 0x74b18a61 50 (P 0x55) (P 0x7e5a)) D),(B 0x7e7873 50 (P 0x7a) (P 0x7f)),(B 0xb184777468625c595655534f4d43 60 (P 0x7e78706c) D)],[(P 0x7776726b68),(P 0x7b7773716e6b686564615f5c58565553),(P 0x8978746b68615f585756),(P 0x94837f7e7776706f6b6a68615f5d),(P 0x7b76736d6b6a686564615f5c5b58565553),(B 0xa577766b6562 59 (P 0x70) (P 0x7a70))],[(P 0x77756b6a68),(B 0x6a 50 (P 0x7a78) (P 0x8978)),(P 0x75746a6968),(B 0x77756f 59 (P 0x81) (P 0x8671)),(B 0x756f6b685e 29 (P 0x777263) (P 0x8063))]]

theorem checkHp0_p36_21 : checkHp0Cert (36) 0x30480180c10086020c800 21 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [29,30,35,44,50,51,59,60,71,74,80,81] hp0Cert_p36_21 = true := by rfl

def hp0Cert_p36_29 : List (List CertTree) :=
[[(P 0x6b),(B 0x998a84766f6c 50 (P 0x7a78) (B 0x857e 30 (P 0x827771) (P 0x878270))),(P 0x84837f7876),(P 0x7e7d7a76),(P 0x859a8a847a76726f6d6c69),(B 0x847774716d6c 50 (P 0x73) (P 0x8985))],[(P 0x877c726e6d6b6a6968),(P 0x7d7a706f6b)],[(B 0x85776865646362 60 (P 0x7a6d6c69) D),(P 0x7a77766d6c),(B 0xa28577686564636261 60 (P 0x786c69) D)],[(B 0x7473726e69635f5e 35 (P 0x87816564) (P 0x87)),(B 0xb2726b6a69635f5c5b5a5551504f4c 50 (P 0x67) (P 0x9a978887a98573)),(B 0x635f5e5c5b5a555150 60 (P 0x7671706f6d6b69605857) D),(B 0x80776b68635f5c5a51504f 60 (P 0x57) D)],[(B 0xa37e746e635f5e5c 60 D D),(B 0x78b28a7e7572696352514f 44 (P 0x6a) (P 0x816a)),(B 0x84837e756f6a696361 59 D (P 0x80)),(P 0x72),(P 0x72),(P 0x87857f7e7d7875726f6a63615e),(P 0x7e7c75746d68),(B 0x7e7563 30 (P 0x81726a62) (P 0x8671706f686562)),(B 0xa3807e75726b63625f5e5c 60 D D)]]

theorem checkHp0_p36_29 : checkHp0Cert (36) 0x30480180c10086020c800 29 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [30,35,44,50,51,59,60,71,74,80,81] hp0Cert_p36_29 = true := by rfl

def hp0Cert_p36_30 : List (List CertTree) :=
[[(B 0x85807aa6a58a8976756f6c6b6965645f5d5a 50 (B 0x6e 44 D (B 0 51 D (X 0 LeafCert.inExtraK0))) (P 0x7d6e)),(P 0x62),(P 0x807d7a787673717066645f5d),(B 0x847771706c6b 35 (P 0x8786857e6f6a69) (P 0x938a86857e6f6a69))],[(P 0x7b766e6d6c6b685f5e5d59)],[(P 0x8077756e6b6865645f5e56504f4c),(P 0x72),(P 0x89807a7776746e6b68656462),(B 0x7e9e897776736e6b6a6968656462605f5e56 50 (P 0x58) (P 0x705c)),(B 0xa98a847b6e6b685f5e564f4c49 60 (B 0x86858377766f60 44 (P 0x55) (P 0x52)) D)],[(B 0x89605f5c58 74 (P 0x7f716f6e6a696556) (B 0x8076716f625b 60 (B 0x8a7f7e69 50 (P 0x7364) (B 0x64 51 D (B 0 59 D (X 0 LeafCert.inExtraK0)))) D)),(P 0x7874716d6a63625f5c),(P 0x7874716d6a63625f5c),(P 0x7a7876706e6a),(B 0xa3807c6e6d6a6865 60 (B 0x83 50 D (P 0x70)) D),(B 0x6e625f5c58565250 60 (P 0x9f98968584766460) D)],[(P 0x807473726e),(P 0x747372),(P 0x72),(P 0x84726e6b),(B 0x827e7473726e6964635f5e 35 (P 0x60) (P 0x89))]]

theorem checkHp0_p36_30 : checkHp0Cert (36) 0x30480180c10086020c800 30 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [35,44,50,51,59,60,71,74,80,81] hp0Cert_p36_30 = true := by rfl

def hp0Cert_p36_35 : List (List CertTree) :=
[[(P 0x918786817c62605d),(B 0x9e998f8a898582807e7a76706f6e6c6966615d5c5a57 44 (P 0x5e5b) (K 0x5b)),(P 0x9186817c62605d),(B 0xa6958a857776716f6c695d585753524e 50 (P 0x9a99827f7e736e5a) (P 0x897e74635a))],[(B 0x7769686261605e5756 60 (P 0x8885736f5a) D),(B 0x8377736a69686564625e5b5a 50 (P 0x66) (B 0x897a 59 (P 0x58) (B 0x71706f61 51 D (K 0))))],[(B 0xa3828076716f6b67605f5c 60 (P 0x69) D),(P 0x6e6b),(B 0x868077766b6261605f5c 50 (P 0x70) (P 0xa6888564))],[(B 0x7c7372646361 60 (P 0x7a76) D),(B 0x7372 51 (P 0x71) (P 0x80)),(P 0x8677737165646361),(P 0x807372716b)]]

theorem checkHp0_p36_35 : checkHp0Cert (36) 0x30480180c10086020c800 35 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [44,50,51,59,60,71,74,80,81] hp0Cert_p36_35 = true := by rfl

def hp0Cert_p36_44 : List (List CertTree) :=
[[(P 0x8482),(P 0x858281)],[(B 0x96898273726f6866 60 (P 0x7d7a7860) D),(B 0x817a66605c5b 60 (P 0x7d78) D),(P 0x7d7b7a787473726d6c6b6a6865)],[(B 0x968982777672 60 (P 0x78) D),(P 0x8177767571706a6968),(P 0x88877e7a78777673726d6c6a686562),(B 0x85847b77726b685e56 60 (P 0x7d7860) D)],[(B 0x75726f6d696463 60 (P 0x868178) D),(P 0x81757271),(P 0x8481807e7875726f6d),(P 0x847c7574),(P 0x77757271)]]

theorem checkHp0_p36_44 : checkHp0Cert (36) 0x30480180c10086020c800 44 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [50,51,59,60,71,74,80,81] hp0Cert_p36_44 = true := by rfl

def hp0Cert_p36_50 : List (List CertTree) :=
[[(P 0x8786858482806361605d5c),(P 0x8786858482806361605d5c)],[(B 0x8583827a 59 (P 0x7c) (P 0x8780)),(P 0x858382),(P 0x6c)],[(B 0x7776 59 D (P 0x87807c)),(P 0x6a6866),(P 0x696866),(P 0x858280787761)],[(P 0x87827e7473),(P 0x6d6a6664),(P 0x7e7d6c6a6664),(P 0x6d6a6664),(B 0xa694868076716f6b 59 D (P 0x7c))],[(P 0x888075737271),(P 0x7f777573726f6d6a6966),(P 0x897f75737271)]]

theorem checkHp0_p36_50 : checkHp0Cert (36) 0x30480180c10086020c800 50 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [51,59,60,71,74,80,81] hp0Cert_p36_50 = true := by rfl

def hp0Cert_p36_51 : List (List CertTree) :=
[[(P 0x87868584836362605d)],[(B 0x828065 60 (P 0x7d) D),(P 0x6f6d6b686764)],[(P 0x83807c),(B 0x85777574737168676561 60 (P 0x7d) D)],[(P 0x777170),(P 0x8a88858376747371706f6b6a6765),(P 0x7c7a77)],[(P 0x807e),(P 0x897e757472)]]

theorem checkHp0_p36_51 : checkHp0Cert (36) 0x30480180c10086020c800 51 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [59,60,71,74,80,81] hp0Cert_p36_51 = true := by rfl

def hp0Cert_p36_59 : List (List CertTree) :=
[[],[(P 0x87716f6b6a68)],[(P 0x87848281807f7e7d7c7776716f6e63)],[(P 0x7e7d6f6d)],[(P 0x84827f7c787572),(P 0x81)]]

theorem checkHp0_p36_59 : checkHp0Cert (36) 0x30480180c10086020c800 59 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [60,71,74,80,81] hp0Cert_p36_59 = true := by rfl

def hp0Cert_p36_60 : List (List CertTree) :=
[[],[(P 0x6d6b6a68)],[(P 0x6f6d),(P 0x827c7a72716e6b)],[(P 0x7b)]]

theorem checkHp0_p36_60 : checkHp0Cert (36) 0x30480180c10086020c800 60 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [71,74,80,81] hp0Cert_p36_60 = true := by rfl

def hp0Cert_p36_71 : List (List CertTree) :=
[]

theorem checkHp0_p36_71 : checkHp0Cert (36) 0x30480180c10086020c800 71 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [74,80,81] hp0Cert_p36_71 = true := by rfl

def hp0Cert_p36_74 : List (List CertTree) :=
[]

theorem checkHp0_p36_74 : checkHp0Cert (36) 0x30480180c10086020c800 74 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [80,81] hp0Cert_p36_74 = true := by rfl

def hp0Cert_p36_80 : List (List CertTree) :=
[]

theorem checkHp0_p36_80 : checkHp0Cert (36) 0x30480180c10086020c800 80 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [81] hp0Cert_p36_80 = true := by rfl

def hp0Cert_p36_81 : List (List CertTree) :=
[]

theorem checkHp0_p36_81 : checkHp0Cert (36) 0x30480180c10086020c800 81 (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) [] hp0Cert_p36_81 = true := by rfl

def treeCert_p36 : List (List (List CertTree)) := [hp0Cert_p36_11,hp0Cert_p36_14,hp0Cert_p36_15,hp0Cert_p36_21,hp0Cert_p36_29,hp0Cert_p36_30,hp0Cert_p36_35,hp0Cert_p36_44,hp0Cert_p36_50,hp0Cert_p36_51,hp0Cert_p36_59,hp0Cert_p36_60,hp0Cert_p36_71,hp0Cert_p36_74,hp0Cert_p36_80,hp0Cert_p36_81]

theorem checkTree_p36 : checkForSCert (36) (inExtraK0 (36)) (inExtra (36)) (inLoss (36)) treeCert_p36 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(36 : Int))) = 0x30480180c10086020c800 := by rfl
  have hA : (Nat.land 0x30480180c10086020c800 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x30480180c10086020c800 = [11,14,15,21,29,30,35,44,50,51,59,60,71,74,80,81] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p36
  refine checkForSCertLoop_cons checkHp0_p36_11 ?_
  refine checkForSCertLoop_cons checkHp0_p36_14 ?_
  refine checkForSCertLoop_cons checkHp0_p36_15 ?_
  refine checkForSCertLoop_cons checkHp0_p36_21 ?_
  refine checkForSCertLoop_cons checkHp0_p36_29 ?_
  refine checkForSCertLoop_cons checkHp0_p36_30 ?_
  refine checkForSCertLoop_cons checkHp0_p36_35 ?_
  refine checkForSCertLoop_cons checkHp0_p36_44 ?_
  refine checkForSCertLoop_cons checkHp0_p36_50 ?_
  refine checkForSCertLoop_cons checkHp0_p36_51 ?_
  refine checkForSCertLoop_cons checkHp0_p36_59 ?_
  refine checkForSCertLoop_cons checkHp0_p36_60 ?_
  refine checkForSCertLoop_cons checkHp0_p36_71 ?_
  refine checkForSCertLoop_cons checkHp0_p36_74 ?_
  refine checkForSCertLoop_cons checkHp0_p36_80 ?_
  refine checkForSCertLoop_cons checkHp0_p36_81 ?_
  rfl

def hp1Cert_p38_9_21 : List CertTree :=
[]

theorem checkHp1_p38_9_21 : checkKAll (38) (68) 9 21 (Nat.land 0x201000240048000200200 (rangeMask 9 21)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (38))))) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) hp1Cert_p38_9_21 = true := by rfl

def hp1Cert_p38_9_39 : List CertTree :=
[(P 0x8884817e7c7b7675706f696766)]

theorem checkHp1_p38_9_39 : checkKAll (38) (86) 9 39 (Nat.land 0x201000240048000200200 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (38))))) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) hp1Cert_p38_9_39 = true := by rfl

def hp1Cert_p38_9_42 : List CertTree :=
[(X 0x827e7c7b7675726f6d6c69676661605e (LeafCert.neither [17,2] [] [17,2] [[(17,1),(29,1),(39,1),(50,1),(51,1),(72,1)],[(2,1),(14,1),(35,1),(54,1),(66,1),(87,1)]] 0x800104004c008820024004 1 [])),(P 0x85827c7876706d6764615e5a57)]

theorem checkHp1_p38_9_42 : checkKAll (38) (89) 9 42 (Nat.land 0x201000240048000200200 (rangeMask 9 42)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 42)) (38))))) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) hp1Cert_p38_9_42 = true := by rfl

def hp1Cert_p38_9_54 : List CertTree :=
[(P 0x8a88878582817c7b766d6a6967615e5d5b58),(B 0x9a8aab7c7067615e58 21 (P 0x78766c63) (X 0x6f63 (LeafCert.inExtraNotLoss 0x100020000000c000800000020 3 [(-25,7),(-19,-6),(-4,-6),(-3,-3),(11,6),(18,8)]))),(B 0xa68a8887827c7b78766d6a6967615e5d5b58 39 (P 0x57) (P 0x66))]

theorem checkHp1_p38_9_54 : checkKAll (38) (101) 9 54 (Nat.land 0x201000240048000200200 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (38))))) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) hp1Cert_p38_9_54 = true := by rfl

def hp1Cert_p38_9_57 : List CertTree :=
[(B 0x8b877c736a6766615e 39 D (B 0x847e 42 (K 0x7260) (K 0x7260))),(P 0x76736f6d6c6766),(B 0x817b736d6c676661 39 (P 0x756f63) (K 0x76726f63)),(B 0x676663 21 (P 0x8b8a736c6a) (P 0x8b8a7b76736c6a))]

theorem checkHp1_p38_9_57 : checkKAll (38) (104) 9 57 (Nat.land 0x201000240048000200200 (rangeMask 9 57)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 57)) (38))))) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) hp1Cert_p38_9_57 = true := by rfl

def hp1Cert_p38_9_72 : List CertTree :=
[(B 0x8a64615e5b5857524f4c4b4948 54 (B 0x756a666345 39 D (P 0x7e)) (B 0x8b7e7c6a66 57 (B 0x674e42 42 D (B 0x87825d 39 D (K 0x51))) (B 0x67634e42 39 (P 0x60) (B 0x84 42 (K 0x5451) (K 0x5451))))),(P 0x726f6c6a6766646361605e5d58575452),(K 0x856f6c6a6766646361605e5d5b58575452),(P 0x7c756d6c6a67666463615e5b58575452),(B 0x8b7c736d64615e5b5857524f4e4c4b4846 54 (P 0x6a45) (B 0 39 (B 0x978884767567 42 (P 0x51) (P 0x54)) (B 0 42 (P 0x6f6763605451) (K 0xb1a68876636054))))]

theorem checkHp1_p38_9_72 : checkKAll (38) (119) 9 72 (Nat.land 0x201000240048000200200 (rangeMask 9 72)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 72)) (38))))) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) hp1Cert_p38_9_72 = true := by rfl

def hp1Cert_p38_9_81 : List CertTree :=
[(B 0x706d6a67615e5b58524f4c4948464542 57 (P 0x9391908b8a78) (B 0x76734b 39 (B 0x847c51 42 (P 0x695a) (B 0x7f 54 D (X 0 LeafCert.inExtraK0))) (P 0x85847e7c51))),(P 0x75726a67666361605d5b5852),(P 0x7672696766646361605b5a),(P 0x7875726d6a6361605a),(P 0x938a787673706d6c6a67615e5b5855524f4c),(B 0x5a52514f4c4b48 57 (P 0x69605e5b5855) (B 0x786c 54 (P 0xc0bbae8a877572696663) (B 0x67bab48a756158 42 (B 0x877b69 21 (B 0 39 (X 0 LeafCert.inExtraK0) (P 0x66)) (P 0x54)) (P 0x7f7c6a69))))]

theorem checkHp1_p38_9_81 : checkKAll (38) (128) 9 81 (Nat.land 0x201000240048000200200 (rangeMask 9 81)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (38))))) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) hp1Cert_p38_9_81 = true := by rfl

def hp0Cert_p38_9 : List (List CertTree) := [hp1Cert_p38_9_21,hp1Cert_p38_9_39,hp1Cert_p38_9_42,hp1Cert_p38_9_54,hp1Cert_p38_9_57,hp1Cert_p38_9_72,hp1Cert_p38_9_81]

theorem checkHp0_p38_9 : checkHp0Cert (38) 0x201000240048000200200 9 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [21,39,42,54,57,72,81] hp0Cert_p38_9 = true := by
  unfold hp0Cert_p38_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p38_9_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p38_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p38_9_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p38_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p38_9_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p38_9_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p38_9_81 ?_
  rfl

def hp0Cert_p38_21 : List (List CertTree) :=
[[(P 0x9794938b8887827b787573706d6c6a6963)],[(P 0x819a8b9c8785827f7b7876736d6a696761)],[(B 0x9688877c7b78766d696763605e 39 (P 0x7f7e6f) (X 0x6f (LeafCert.neither [29,30] [(50,[(-7,1)])] [29,30] [[(29,1),(50,1),(51,1),(65,1),(72,1),(87,1)],[(30,1),(50,1),(51,1),(66,1),(71,1),(86,1)]] 0x800102000c000020000000 1 [(-7,-2)]))),(B 0x888582a28b8a736d6a6764615e5451 39 (B 0x8466 42 (X 0x785a (LeafCert.neitherK0 [(87,[(-28,-1),(-16,1),(-10,1),(-7,-1)]),(29,[(-10,1),(-7,-1)]),(47,[(-10,2),(14,1)]),(11,[(-10,-1)])])) D) (P 0xa08784817e7566))],[(P 0x9784b8857c7675736d6c6a676664635e5855),(B 0x887cae9d7f7876736d696764635e5855 39 (P 0x7e66605d) (K 0x72605d)),(P 0xb585827c7675736d6c6a6766645e5855),(B 0x645e5a584f 42 (B 0xc4b187827b7876736d6c695d 39 (P 0x6a) (P 0x7f7c)) D)],[(B 0x645d5a 42 (P 0x817e7b72706f6c6966605b) D),(B 0x7e7b72706d69605d 54 (P 0x766761) (P 0x6f6761)),(B 0x6d6a6764615e5b5a585755 42 (B 0x877b6960 39 (P 0x66) (B 0 54 (P 0x6f) (B 0 57 (P 0x6c) (X 0 LeafCert.inExtraK0)))) D)]]

theorem checkHp0_p38_21 : checkHp0Cert (38) 0x201000240048000200200 21 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [39,42,54,57,72,81] hp0Cert_p38_21 = true := by rfl

def hp0Cert_p38_39 : List (List CertTree) :=
[[],[(X 0xa9a69a8b8a878482817f7c7b7876757069676663615e5b58 (LeafCert.neither [14] [(105,[(-28,-1)])] [105] [[(14,1),(17,1),(26,1),(29,1),(32,-1),(35,1),(96,1),(105,2),(117,1)]] 0 1 []))],[(P 0x8a888584827f7c7b767573706c6a6663)],[(B 0x88ae857f7873706d6967645d5b5554 54 (P 0x817e7c7566) (P 0x8b8a7e7c75))],[(B 0x8472706f69666361 54 (P 0x7c73) (P 0x85817f6a))]]

theorem checkHp0_p38_39 : checkHp0Cert (38) 0x201000240048000200200 39 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [42,54,57,72,81] hp0Cert_p38_39 = true := by rfl

def hp0Cert_p38_42 : List (List CertTree) :=
[[],[(P 0x66)],[(P 0xa68885847f7e7c7876736664)],[(P 0x87827e7c76757372706a696761),(P 0x7e7876757372706f6d6c6a69),(B 0x877c7b73 54 (P 0x75) (P 0x7e))]]

theorem checkHp0_p38_42 : checkHp0Cert (38) 0x201000240048000200200 42 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [54,57,72,81] hp0Cert_p38_42 = true := by rfl

def hp0Cert_p38_54 : List (List CertTree) :=
[]

theorem checkHp0_p38_54 : checkHp0Cert (38) 0x201000240048000200200 54 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [57,72,81] hp0Cert_p38_54 = true := by rfl

def hp0Cert_p38_57 : List (List CertTree) :=
[]

theorem checkHp0_p38_57 : checkHp0Cert (38) 0x201000240048000200200 57 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [72,81] hp0Cert_p38_57 = true := by rfl

def hp0Cert_p38_72 : List (List CertTree) :=
[]

theorem checkHp0_p38_72 : checkHp0Cert (38) 0x201000240048000200200 72 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [81] hp0Cert_p38_72 = true := by rfl

def hp0Cert_p38_81 : List (List CertTree) :=
[]

theorem checkHp0_p38_81 : checkHp0Cert (38) 0x201000240048000200200 81 (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) [] hp0Cert_p38_81 = true := by rfl

def treeCert_p38 : List (List (List CertTree)) := [hp0Cert_p38_9,hp0Cert_p38_21,hp0Cert_p38_39,hp0Cert_p38_42,hp0Cert_p38_54,hp0Cert_p38_57,hp0Cert_p38_72,hp0Cert_p38_81]

theorem checkTree_p38 : checkForSCert (38) (inExtraK0 (38)) (inExtra (38)) (inLoss (38)) treeCert_p38 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(38 : Int))) = 0x201000240048000200200 := by rfl
  have hA : (Nat.land 0x201000240048000200200 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x201000240048000200200 = [9,21,39,42,54,57,72,81] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p38
  refine checkForSCertLoop_cons checkHp0_p38_9 ?_
  refine checkForSCertLoop_cons checkHp0_p38_21 ?_
  refine checkForSCertLoop_cons checkHp0_p38_39 ?_
  refine checkForSCertLoop_cons checkHp0_p38_42 ?_
  refine checkForSCertLoop_cons checkHp0_p38_54 ?_
  refine checkForSCertLoop_cons checkHp0_p38_57 ?_
  refine checkForSCertLoop_cons checkHp0_p38_72 ?_
  refine checkForSCertLoop_cons checkHp0_p38_81 ?_
  rfl

def hp1Cert_p39_0_5 : List CertTree :=
[]

theorem checkHp1_p39_0_5 : checkKAll (39) (44) 0 5 (Nat.land 0x120840200840904008821 (rangeMask 0 5)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 5)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 5)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 5)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_5 = true := by rfl

def hp1Cert_p39_0_11 : List CertTree :=
[]

theorem checkHp1_p39_0_11 : checkKAll (39) (50) 0 11 (Nat.land 0x120840200840904008821 (rangeMask 0 11)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 11)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 11)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 11)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_11 = true := by rfl

def hp1Cert_p39_0_26 : List CertTree :=
[(P 0x82),(P 0x80),(P 0x80)]

theorem checkHp1_p39_0_26 : checkKAll (39) (65) 0 26 (Nat.land 0x120840200840904008821 (rangeMask 0 26)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 26)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 26)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_26 = true := by rfl

def hp1Cert_p39_0_32 : List CertTree :=
[(P 0x867c7776),(P 0x78776f6e),(P 0x8a85848281777471706e6765)]

theorem checkHp1_p39_0_32 : checkKAll (39) (71) 0 32 (Nat.land 0x120840200840904008821 (rangeMask 0 32)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 32)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 32)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_32 = true := by rfl

def hp1Cert_p39_0_35 : List CertTree :=
[(P 0x7b6c6b),(P 0x8c8a81807d7473716e6d6b6a6564),(P 0x81af95928f8c8986837774716e6b655f5e)]

theorem checkHp1_p39_0_35 : checkKAll (39) (74) 0 35 (Nat.land 0x120840200840904008821 (rangeMask 0 35)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_35 = true := by rfl

def hp1Cert_p39_0_42 : List CertTree :=
[(B 0 11 (P 0x78) (B 0 15 (P 0x88) (B 0 26 (B 0 32 (P 0x77) (B 0 35 D (X 0 LeafCert.inExtraK0))) (P 0x7d)))),(P 0x7b)]

theorem checkHp1_p39_0_42 : checkKAll (39) (81) 0 42 (Nat.land 0x120840200840904008821 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_42 = true := by rfl

def hp1Cert_p39_0_47 : List CertTree :=
[(P 0x86807c726f6d6c686765),(P 0x8078756d),(P 0x7d78766f6e6a68655f),(P 0x7d746e),(P 0x7f78766f6e6a68655f),(P 0x8a76a68c8683807d746e6b68655f),(P 0x69686765)]

theorem checkHp1_p39_0_47 : checkKAll (39) (86) 0 47 (Nat.land 0x120840200840904008821 (rangeMask 0 47)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 47)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 47)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_47 = true := by rfl

def hp1Cert_p39_0_57 : List CertTree :=
[(P 0x87736f6e6a65),(P 0x736f6e),(P 0x736f6e)]

theorem checkHp1_p39_0_57 : checkKAll (39) (96) 0 57 (Nat.land 0x120840200840904008821 (rangeMask 0 57)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_57 = true := by rfl

def hp1Cert_p39_0_66 : List CertTree :=
[]

theorem checkHp1_p39_0_66 : checkKAll (39) (105) 0 66 (Nat.land 0x120840200840904008821 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_66 = true := by rfl

def hp1Cert_p39_0_71 : List CertTree :=
[(B 0x6f676564615856 26 (B 0x6a 42 (P 0x7a) (P 0x72)) (P 0x87)),(B 0x6e6b65615f56535250 47 (P 0x6f686758) (B 0x8c58 26 (P 0x695a) (P 0xa196877d7c))),(P 0x878580766e6b686766655f5e5856535250),(B 0xa77b766c6561 15 (P 0x6e5f) (P 0x825f)),(P 0x5a5856)]

theorem checkHp1_p39_0_71 : checkKAll (39) (110) 0 71 (Nat.land 0x120840200840904008821 (rangeMask 0 71)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 71)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 71)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_71 = true := by rfl

def hp1Cert_p39_0_77 : List CertTree :=
[(B 0x8680716c67625856544e4a49 32 (P 0x775f50) (B 0 35 D (B 0 42 (P 0xbaaba798897a) (B 0 57 (P 0x83817263) (B 0xbb7263 47 D (P 0x877c6e6d)))))),(P 0x80787271696563625a5856544f),(B 0x7571655956504f4a49 32 (P 0xb0ab9c8c7e6f61) (B 0 47 (P 0x74bbaba98c857e7d7667) (P 0x74bbbaacab8c7d766867))),(P 0x7165625e),(P 0x8e8c7d76676562),(P 0x6e6c65625f),(P 0x5756544f),(B 0xb46b62615650434140 15 (P 0xc1bb837a746e645f59) (B 0x6e5f58 26 (P 0x7c7a6a64) (P 0x67c49f837c64)))]

theorem checkHp1_p39_0_77 : checkKAll (39) (116) 0 77 (Nat.land 0x120840200840904008821 (rangeMask 0 77)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 77)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 77)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_77 = true := by rfl

def hp1Cert_p39_0_80 : List CertTree :=
[(P 0x65),(P 0x6a),(P 0x9e8a83807d74716e65625f5e5c5956534f4a494746444341403e),(P 0x6d6a6665625f5e5c5b5956534f),(P 0x89837a716b6865625f5c5b565553524c4a49474443413d3735),(B 0x7165625f5c5b59564f3d31 71 (P 0x68615e52) (B 0xbb7a6b55 5 (P 0x6c) (P 0x64)))]

theorem checkHp1_p39_0_80 : checkKAll (39) (119) 0 80 (Nat.land 0x120840200840904008821 (rangeMask 0 80)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 80)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 80)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_0_80 = true := by rfl

def hp0Cert_p39_0 : List (List CertTree) := [hp1Cert_p39_0_5,hp1Cert_p39_0_11,hp1Cert_p39_0_26,hp1Cert_p39_0_32,hp1Cert_p39_0_35,hp1Cert_p39_0_42,hp1Cert_p39_0_47,hp1Cert_p39_0_57,hp1Cert_p39_0_66,hp1Cert_p39_0_71,hp1Cert_p39_0_77,hp1Cert_p39_0_80]

theorem checkHp0_p39_0 : checkHp0Cert (39) 0x120840200840904008821 0 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [5,11,15,26,32,35,42,47,57,66,71,77,80] hp0Cert_p39_0 = true := by
  unfold hp0Cert_p39_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_5 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_11 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_0_80 ?_
  rfl

def hp1Cert_p39_5_15 : List CertTree :=
[]

theorem checkHp1_p39_5_15 : checkKAll (39) (59) 5 15 (Nat.land 0x120840200840904008821 (rangeMask 5 15)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_15 = true := by rfl

def hp1Cert_p39_5_26 : List CertTree :=
[(P 0x75)]

theorem checkHp1_p39_5_26 : checkKAll (39) (70) 5 26 (Nat.land 0x120840200840904008821 (rangeMask 5 26)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (peelOutside (70) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_26 = true := by rfl

def hp1Cert_p39_5_32 : List CertTree :=
[(P 0x827e),(P 0x757372),(P 0x8b7e)]

theorem checkHp1_p39_5_32 : checkKAll (39) (76) 5 32 (Nat.land 0x120840200840904008821 (rangeMask 5 32)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_32 = true := by rfl

def hp1Cert_p39_5_35 : List CertTree :=
[(B 0x7c7370b58c8985827e726f6b6a6763 15 (P 0x6e) D),(P 0x7e),(P 0x6d6b6a676463),(B 0x7e7776726f6c6b 15 (P 0x7d6e) D)]

theorem checkHp1_p39_5_35 : checkKAll (39) (79) 5 35 (Nat.land 0x120840200840904008821 (rangeMask 5 35)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_35 = true := by rfl

def hp1Cert_p39_5_42 : List CertTree :=
[(B 0x83756f6c6a69 35 (P 0x827e7d7b64) (B 0x64 26 (P 0x817e78) (P 0xa78b82))),(P 0x7e),(P 0x7d736f),(P 0x7e),(P 0x8f8c857e7b74736f6c6b6a69)]

theorem checkHp1_p39_5_42 : checkKAll (39) (86) 5 42 (Nat.land 0x120840200840904008821 (rangeMask 5 42)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_42 = true := by rfl

def hp1Cert_p39_5_47 : List CertTree :=
[(B 0x72716f6c63615f 15 (P 0x6e6d62) D),(P 0x7572716d6c6867656362),(B 0x8380716f6c605f 35 (P 0x7b) (B 0x8a89 15 (P 0x62) (B 0x7d68 32 (P 0x6764) (B 0x8c8b7367 26 (B 0x6d 11 (P 0x5e) (X 0 LeafCert.inExtraK0)) (P 0x726d)))))]

theorem checkHp1_p39_5_47 : checkKAll (39) (91) 5 47 (Nat.land 0x120840200840904008821 (rangeMask 5 47)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_47 = true := by rfl

def hp1Cert_p39_5_57 : List CertTree :=
[(B 0x756a61605b5a55 42 (P 0x6d6c6964) (B 0x5d 15 (B 0x846e62 26 (P 0x88726f6964) (P 0xb68b82)) D)),(P 0x7e6f6d6a6862605f5e5b5a),(B 0x8684826f6a 15 (B 0x9c8c877f 35 (P 0x73) (P 0x88)) D),(P 0x69),(P 0x6c6b6a),(B 0xaf837a6f605e 32 (P 0x7369) (B 0x7e76 15 (P 0x7367) (B 0 26 (P 0x736d) (B 0x63 35 (X 0x817b726c64 LeafCert.inExtraK0) (K 0x8882816c64))))),(B 0x716f6a68605f5e5b5a 26 (B 0xb6a7877c6d 42 (B 0x5d 32 (P 0x67) (B 0 35 (P 0x64) (X 0 LeafCert.inExtraK0))) D) (P 0x8c8887817c726d63))]

theorem checkHp1_p39_5_57 : checkKAll (39) (101) 5 57 (Nat.land 0x120840200840904008821 (rangeMask 5 57)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_57 = true := by rfl

def hp1Cert_p39_5_66 : List CertTree :=
[(B 0x8475706664615b 15 (P 0x685e) (P 0x8b6a5e)),(P 0x8774706a6866645f5957555451),(P 0x7cafaca99c86847f69665e5b),(P 0x97908a76726f6d6c69665e),(P 0x84807e7170685e5b),(B 0x6664 35 (B 0x897b 15 (P 0x6a685f) (P 0xaf8c7d74)) (P 0x9a897b))]

theorem checkHp1_p39_5_66 : checkKAll (39) (110) 5 66 (Nat.land 0x120840200840904008821 (rangeMask 5 66)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 66)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_66 = true := by rfl

def hp1Cert_p39_5_71 : List CertTree :=
[(P 0x887aafa9a384786b6968615b58),(P 0x7e7a6e6b6a6563615f5b),(B 0x826b6a6865 35 (P 0x6d) (P 0x73)),(P 0xa59e8368656361),(B 0x6b686658 11 (P 0x8b847a706a65615b5a) (P 0x8c7a786a655b5a55))]

theorem checkHp1_p39_5_71 : checkKAll (39) (115) 5 71 (Nat.land 0x120840200840904008821 (rangeMask 5 71)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_71 = true := by rfl

def hp1Cert_p39_5_77 : List CertTree :=
[(B 0x62554e 15 (P 0x8474706a6865615f5b595350) (B 0x655f53 42 (P 0x7a746c6b69) D)),(B 0xba756853504e4a49464544 11 (P 0x847a706b6a655b5955) (B 0x746d6a65635b5955 32 (P 0x6c64) (P 0xa387))),(B 0x6254534e 42 (B 0x806e6c5f5d5a 11 (P 0x63615e5b) (P 0x82817f7a74635b)) D),(B 0x88b58c7f7c78706a656362615e5554524f4e4a 42 (P 0x51) D),(B 0xb6857d7b67625e58544e 11 (P 0x826a65524f) (P 0x6d6a65615f5b554f)),(B 0x7e6e6c625f5e 11 (P 0x78726a6963) (B 0x8172696763 35 D (K 0x64))),(B 0xb8b4978c87857f7d767167625e58544e 11 (P 0x6a52) (P 0x73706d)),(B 0x6253 42 (B 0x8a806f5f5a 11 (P 0x6c6a6954) (B 0x7a74 35 (P 0xa7988983827b6c) (B 0xbcbb89816e6c 26 (P 0x82) (B 0x4f 32 (P 0x55) (B 0 47 D (K 0)))))) D),(P 0x867766625753514a4946),(B 0x6b6562615b55524e 47 (B 0xa58b857e6459 15 (P 0x53) (P 0x9a8c)) (P 0x9d8b7e))]

theorem checkHp1_p39_5_77 : checkKAll (39) (121) 5 77 (Nat.land 0x120840200840904008821 (rangeMask 5 77)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_77 = true := by rfl

def hp1Cert_p39_5_80 : List CertTree :=
[(B 0x5f5c584e 66 (P 0x8b8178b7a884665754) (B 0xa8846954 71 (P 0x7f6a62615e5552) (B 0x6a5e554f 15 (P 0x68646250) (B 0x62 42 (P 0x706b) D)))),(B 0x6e6a686563625c5853 32 (P 0x6c61) (B 0x80 47 (P 0x70) (P 0x7e71))),(B 0x8471625e54504f 42 (P 0xada19c87807f6e5f5c) D),(B 0x8c887663625e5d5c 42 (P 0x6b5f) D),(P 0x716e6b646362605f5e5d),(B 0xafa68b7c7271676362615e 42 (P 0x605f) D),(P 0x978c8a7b7a72716f6a63605f5e5b5451504f),(P 0x8378747166625f5e5754504f49484746),(B 0x6a6362615f5c5855524e4c49474645 57 (P 0xa87e7a5d) (B 0x7e7a5d 26 (P 0x7f) (P 0x7f5b))),(B 0x62473e3c 15 (B 0x68655c5853504e41 42 (P 0x6c6b) (B 0x746e6b 11 (P 0x844c) (P 0x85af824c))) (B 0x7150 57 (P 0xbcbab9b6998a7b7a4e) (B 0x7a4e 42 (P 0x806e6b635f5d5c) D)))]

theorem checkHp1_p39_5_80 : checkKAll (39) (124) 5 80 (Nat.land 0x120840200840904008821 (rangeMask 5 80)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_5_80 = true := by rfl

def hp0Cert_p39_5 : List (List CertTree) := [hp1Cert_p39_5_15,hp1Cert_p39_5_26,hp1Cert_p39_5_32,hp1Cert_p39_5_35,hp1Cert_p39_5_42,hp1Cert_p39_5_47,hp1Cert_p39_5_57,hp1Cert_p39_5_66,hp1Cert_p39_5_71,hp1Cert_p39_5_77,hp1Cert_p39_5_80]

theorem checkHp0_p39_5 : checkHp0Cert (39) 0x120840200840904008821 5 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [11,15,26,32,35,42,47,57,66,71,77,80] hp0Cert_p39_5 = true := by
  unfold hp0Cert_p39_5
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_5_80 ?_
  rfl

def hp1Cert_p39_11_15 : List CertTree :=
[]

theorem checkHp1_p39_11_15 : checkKAll (39) (65) 11 15 (Nat.land 0x120840200840904008821 (rangeMask 11 15)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_15 = true := by rfl

def hp1Cert_p39_11_26 : List CertTree :=
[(P 0x7b78)]

theorem checkHp1_p39_11_26 : checkKAll (39) (76) 11 26 (Nat.land 0x120840200840904008821 (rangeMask 11 26)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_26 = true := by rfl

def hp1Cert_p39_11_32 : List CertTree :=
[(P 0x847b7877767372)]

theorem checkHp1_p39_11_32 : checkKAll (39) (82) 11 32 (Nat.land 0x120840200840904008821 (rangeMask 11 32)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 32)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_32 = true := by rfl

def hp1Cert_p39_11_35 : List CertTree :=
[(P 0x8c84827c7876),(B 0x9488a689827d777675726b696763 15 (P 0x5f) D)]

theorem checkHp1_p39_11_35 : checkKAll (39) (85) 11 35 (Nat.land 0x120840200840904008821 (rangeMask 11 35)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 35)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_35 = true := by rfl

def hp1Cert_p39_11_42 : List CertTree :=
[(B 0x847b76726f 32 (P 0x73) (B 0x7e7c 35 D (B 0x70 26 D (K 0)))),(P 0x8882817c7b7876757473706f6d6c69),(P 0x7e7d7c7b77767573706e6c6a6160),(P 0xa788827d7c7b7a75746f6c6b605d)]

theorem checkHp1_p39_11_42 : checkKAll (39) (92) 11 42 (Nat.land 0x120840200840904008821 (rangeMask 11 42)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_42 = true := by rfl

def hp1Cert_p39_11_47 : List CertTree :=
[(B 0x8c78b08471686361 42 (P 0x60) (P 0x7b7264)),(P 0x8c89837d767572716f6e6861605f58)]

theorem checkHp1_p39_11_47 : checkKAll (39) (97) 11 47 (Nat.land 0x120840200840904008821 (rangeMask 11 47)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_47 = true := by rfl

def hp1Cert_p39_11_57 : List CertTree :=
[(B 0x846c6a6763626160 32 (P 0x77736f) (B 0x6f 35 D (B 0x7c70 47 (P 0x7164) (B 0x64 42 D (B 0x6d 26 D (K 0)))))),(P 0x8c7c7877756e6c),(P 0x72),(P 0x8a8984837b7a7875726f6c69646361605e5d5554),(P 0x87827d7b756d6c6a686766635e5d55544f4e)]

theorem checkHp1_p39_11_57 : checkKAll (39) (107) 11 57 (Nat.land 0x120840200840904008821 (rangeMask 11 57)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_57 = true := by rfl

def hp1Cert_p39_11_66 : List CertTree :=
[(P 0x84837f74706e6a66646261),(B 0xb68b868175665e 32 (P 0x6f6e6961) (P 0xa19d7e726a6961)),(P 0x777573706f6e696663),(P 0x74706b6a66),(P 0x757170),(B 0xbbb68481756c67665d5a57 26 (P 0x837e7872695b) (P 0x7f7a735b))]

theorem checkHp1_p39_11_66 : checkKAll (39) (116) 11 66 (Nat.land 0x120840200840904008821 (rangeMask 11 66)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 66)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_66 = true := by rfl

def hp1Cert_p39_11_71 : List CertTree :=
[(B 0x847c6e6562615f59545352 66 (P 0x51) (B 0x55 26 D (B 0x7f 35 D (B 0 47 D (B 0x70 42 (B 0x6b69 57 D (K 0x63)) (B 0x6b69 57 (K 0x635a) (K 0x635a))))))),(B 0x816a696865635a59555452504b4746 42 (P 0x7b706c64615d51) D),(P 0x8882767472706d6a6867656463615e5b5a5958555250),(B 0x7e7b726c6b6a5655 35 D (K 0x6d)),(P 0x887f78767472706d6a6867656463615e5b5a5958555250),(B 0x837c6f6c686563625e5d59555452504f4e4745 42 D D),(P 0x8c86847f7a706b6a686665615b5a5955)]

theorem checkHp1_p39_11_71 : checkKAll (39) (121) 11 71 (Nat.land 0x120840200840904008821 (rangeMask 11 71)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_71 = true := by rfl

def hp1Cert_p39_11_77 : List CertTree :=
[(B 0x69c0bbb68468585453504f4b4a494642 57 (P 0x6f6d6751) (P 0x78aba7a57b)),(B 0x82696563625f5e5a5854534f 42 (P 0x6b675c) D),(P 0x887c76736d6967656463625f5a58),(P 0x76706d6a696765646362615f),(P 0x74706f6a69),(P 0x8674706a666562615f5b),(P 0x8bafa97a766562615f5b58)]

theorem checkHp1_p39_11_77 : checkKAll (39) (127) 11 77 (Nat.land 0x120840200840904008821 (rangeMask 11 77)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 77)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_77 = true := by rfl

def hp1Cert_p39_11_80 : List CertTree :=
[(B 0x6e6865625c5854 57 (P 0x846c67) (B 0xb07a67 66 (P 0x5a) (P 0x84))),(B 0x7f7169625f5e5c5a5554504b4947 42 (P 0x7056) D),(B 0xa97f7c76716a6962615f5e5c5a555450 35 D (P 0x674f)),(P 0x6763625f5e5c5a555450),(P 0x716c69),(B 0x8c817871625f5e5c 42 D D),(B 0x716862615c504c4b49474342 42 (P 0x7473706b695e5856) D),(B 0xa884625f5c5854 57 (P 0x948a877b7a6c) (B 0xb07a 35 (P 0x5b) (B 0x67 32 (P 0x7c6a6155) (B 0x7f 47 (P 0x706d6461) (P 0x857c766d)))))]

theorem checkHp1_p39_11_80 : checkKAll (39) (130) 11 80 (Nat.land 0x120840200840904008821 (rangeMask 11 80)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 80)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_11_80 = true := by rfl

def hp0Cert_p39_11 : List (List CertTree) := [hp1Cert_p39_11_15,hp1Cert_p39_11_26,hp1Cert_p39_11_32,hp1Cert_p39_11_35,hp1Cert_p39_11_42,hp1Cert_p39_11_47,hp1Cert_p39_11_57,hp1Cert_p39_11_66,hp1Cert_p39_11_71,hp1Cert_p39_11_77,hp1Cert_p39_11_80]

theorem checkHp0_p39_11 : checkHp0Cert (39) 0x120840200840904008821 11 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [15,26,32,35,42,47,57,66,71,77,80] hp0Cert_p39_11 = true := by
  unfold hp0Cert_p39_11
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_11_80 ?_
  rfl

def hp1Cert_p39_15_26 : List CertTree :=
[]

theorem checkHp1_p39_15_26 : checkKAll (39) (80) 15 26 (Nat.land 0x120840200840904008821 (rangeMask 15 26)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_26 = true := by rfl

def hp1Cert_p39_15_32 : List CertTree :=
[(P 0x81807d726e696765)]

theorem checkHp1_p39_15_32 : checkKAll (39) (86) 15 32 (Nat.land 0x120840200840904008821 (rangeMask 15 32)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_32 = true := by rfl

def hp1Cert_p39_15_35 : List CertTree :=
[(P 0x81807f6362),(P 0x72afa189858482807e7d7b77767574736e6b625f5e)]

theorem checkHp1_p39_15_35 : checkKAll (39) (89) 15 35 (Nat.land 0x120840200840904008821 (rangeMask 15 35)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_35 = true := by rfl

def hp1Cert_p39_15_42 : List CertTree :=
[(B 0x8a7c7b76 32 (P 0x77) (B 0x7e 26 (P 0x78) (K 0x7d)))]

theorem checkHp1_p39_15_42 : checkKAll (39) (96) 15 42 (Nat.land 0x120840200840904008821 (rangeMask 15 42)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_42 = true := by rfl

def hp1Cert_p39_15_47 : List CertTree :=
[(P 0x8a8783817f7872716d),(P 0x7d78706968605f),(P 0x8988827d766c6b6a6863625f),(P 0x83827b7672716e69686765)]

theorem checkHp1_p39_15_47 : checkKAll (39) (101) 15 47 (Nat.land 0x120840200840904008821 (rangeMask 15 47)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 47)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 47)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_47 = true := by rfl

def hp1Cert_p39_15_57 : List CertTree :=
[(P 0x867473),(P 0x7773),(K 0x7b7473),(B 0x7b716e6c 26 (P 0x69) (P 0x87827d73))]

theorem checkHp1_p39_15_57 : checkKAll (39) (111) 15 57 (Nat.land 0x120840200840904008821 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_57 = true := by rfl

def hp1Cert_p39_15_66 : List CertTree :=
[(P 0x8674706a),(P 0x74),(P 0x7f746e6a68)]

theorem checkHp1_p39_15_66 : checkKAll (39) (120) 15 66 (Nat.land 0x120840200840904008821 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_66 = true := by rfl

def hp1Cert_p39_15_71 : List CertTree :=
[(P 0x867f7a78706b6965),(B 0x7d726e6765 47 D (B 0 42 (K 0x816d6b) (K 0x88816b))),(K 0x8a8880766e),(P 0x6f6e6d6b68),(B 0x7a736e6c676562615f 42 D (B 0x82 47 D (B 0 35 (K 0x6d64) (K 0x6d64)))),(P 0x8c7a6e6b6a656362615f5a5958)]

theorem checkHp1_p39_15_71 : checkKAll (39) (125) 15 71 (Nat.land 0x120840200840904008821 (rangeMask 15 71)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_71 = true := by rfl

def hp1Cert_p39_15_77 : List CertTree :=
[(P 0x7472bbb2866d696865635b5a595853504f),(P 0x76),(P 0x746d6c68),(P 0xa19d9c8c85837e7674716f6e68666561),(P 0x746d6c68),(P 0x867f74706d6a696865635f5753504f),(B 0xb46b5f5b52504f 26 (P 0x8b897f7a7064) (B 0x9f7c64 42 (P 0xa39e918a89) (B 0x89746e 47 D (P 0x8273))))]

theorem checkHp1_p39_15_77 : checkKAll (39) (131) 15 77 (Nat.land 0x120840200840904008821 (rangeMask 15 77)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_77 = true := by rfl

def hp1Cert_p39_15_80 : List CertTree :=
[(P 0x86746d686563625c),(P 0x76746d6c6a68),(P 0x6d605c5958),(P 0x7a6f6d6a68),(P 0x96847f746a68666562),(B 0x896e65625c595853504f4c49474644 66 (P 0x8c845e48) (B 0xc4845e 47 (P 0x74) (B 0x8771 26 (P 0x86785b) (B 0x7f5b 57 D (B 0 35 (B 0x6d64 42 (X 0 LeafCert.inExtraK0) (P 0x6b)) (B 0x6d64 42 (P 0x74) (P 0x6b))))))),(B 0x58c4846865625c53504c 42 (P 0x7d766e6b) (B 0x746e6b 47 (P 0x70) (B 0x7f71 35 (P 0x856c) (P 0x9f9c85))))]

theorem checkHp1_p39_15_80 : checkKAll (39) (134) 15 80 (Nat.land 0x120840200840904008821 (rangeMask 15 80)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 80)) (39))))) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) hp1Cert_p39_15_80 = true := by rfl

def hp0Cert_p39_15 : List (List CertTree) := [hp1Cert_p39_15_26,hp1Cert_p39_15_32,hp1Cert_p39_15_35,hp1Cert_p39_15_42,hp1Cert_p39_15_47,hp1Cert_p39_15_57,hp1Cert_p39_15_66,hp1Cert_p39_15_71,hp1Cert_p39_15_77,hp1Cert_p39_15_80]

theorem checkHp0_p39_15 : checkHp0Cert (39) 0x120840200840904008821 15 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [26,32,35,42,47,57,66,71,77,80] hp0Cert_p39_15 = true := by
  unfold hp0Cert_p39_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p39_15_80 ?_
  rfl

def hp0Cert_p39_26 : List (List CertTree) :=
[[(P 0xa9a59c8b8786858481807f7e7c7a7877726e6c69)],[(B 0x83807f7d5c54 32 (P 0x73) (B 0x8b7c7873 35 D (X 0 LeafCert.inExtraK0)))],[(B 0xbbafa5868483776f696357514c 42 (P 0x7e54) D),(B 0x8c8b898684787269635e51 42 (P 0x7f54) D),(P 0x878382817b78766e61),(B 0x7c7b78767066635e5d5a51 42 (X 0x837d72 LeafCert.inExtraK0) D)],[(B 0x8778b0afa9a7988b846f66 42 (P 0x6e) D),(P 0x9a897b76736b6a696766635e5b5a57),(P 0xa7847f7e7a706e5d5c5b57),(P 0x9a897b76736b6a696766635b5a57)],[(P 0x7f7a7876),(P 0x78),(P 0x7a78625e5d595552),(P 0x8c86847f7a706b6a69686564)],[(P 0x827e78706f6a65),(B 0x6765 32 D (P 0x7f78746d6a)),(B 0x81806762 32 D (B 0x74726b6a65 47 D (P 0x64))),(P 0x86776766625e5b),(P 0x827f7a78706a65)],[(B 0x998a7f7a71706b6a6261605e5c55525150 35 D (P 0x7673584f)),(P 0x918b7f78737163625e5c5a58555150),(B 0x8071625f5e 35 (P 0x78746d) (P 0x878381767464)),(B 0xa6a59a8c8b847169625f5e5b 42 D D),(B 0x7f787673716d6863625e5c5a58555150 42 (P 0x56) D),(B 0x8471625150 35 (P 0x827f786763) (B 0x7f6758 42 (B 0xbebb807b5c 32 (P 0x6152) (P 0x85817876)) D))]]

theorem checkHp0_p39_26 : checkHp0Cert (39) 0x120840200840904008821 26 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [32,35,42,47,57,66,71,77,80] hp0Cert_p39_26 = true := by rfl

def hp0Cert_p39_32 : List (List CertTree) :=
[[(P 0x8b8a8887827a787673706d)],[(B 0xa9a6a3978c8b88878583807f7e7c78716f6861605e5b575552 42 (P 0x5a) D),(P 0x6e6d)],[(B 0x726f6a615e575251 47 (P 0x9f9c8c8988878581807f7e787158) (B 0xa3948c8a88b2988b89807f787058 42 (K 0x695a55) D)),(K 0x807f7e7d7b78767372706f6c6a69676463615f5e5d5a57)],[(P 0x8c8a847b7872706f),(P 0x7d7a7674),(P 0x83817f7b7667666563615e5a)],[(B 0x8b7f7473706e6a656461605f5b5755 47 (P 0x7158) (P 0x6c58))],[(B 0x88827a73716b6a69676261605c5b 42 (P 0x745f) D),(B 0x8774716b6a696160 47 (P 0xa69c8580) (P 0x85807364)),(P 0x5e5c5b)]]

theorem checkHp0_p39_32 : checkHp0Cert (39) 0x120840200840904008821 32 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [35,42,47,57,66,71,77,80] hp0Cert_p39_32 = true := by rfl

def hp0Cert_p39_35 : List (List CertTree) :=
[[],[(P 0x8a8785838281807d7c6e5c5b)],[(B 0x9e94918a817c7a726f6e6d6b6961605e5d5c 47 (P 0x78765a58) (X 0x76736758 (LeafCert.neither [44,14] [(51,[(-13,-1)])] [44,14] [[(44,1),(51,1),(65,1),(66,1),(72,1),(87,1)],[(14,1),(21,1),(29,-1),(51,-1),(80,-1),(87,-1),(95,1),(117,1)]] 0x8001060008100000000000 1 [])))],[(P 0x7f7c7b7a7472706d)],[(B 0x8a7674736d6c 57 (P 0x7b) (B 0x7b7a 47 D (K 0))),(P 0x8c7a787673)],[(B 0xac9e948a74655f5b5a55 66 (P 0x776b676357) (B 0xb27c7a6f6b635e 47 D (B 0 57 (K 0x6e6c) (K 0x6e6c)))),(B 0x676562 42 (B 0x8a6b5f 57 (P 0x7b74) (B 0x89887b7a6e6c 47 (P 0x64) (B 0x8c 66 D (K 0)))) D)],[(P 0x9e9d99948a7167625f),(B 0x7f7167625b5a 71 (P 0x6d6c6a5e5c) (B 0x807c6d655e 42 (P 0x948a89885c) D))]]

theorem checkHp0_p39_35 : checkHp0Cert (39) 0x120840200840904008821 35 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [42,47,57,66,71,77,80] hp0Cert_p39_35 = true := by rfl

def hp0Cert_p39_42 : List (List CertTree) :=
[[],[(P 0x69676361605f5e5d5c)],[(P 0x685f5c),(P 0x64635f)],[],[(P 0x837c7876716f615f5c),(K 0x8887827d7b7a76746d6b67),(P 0x7776746d6b69655f),(B 0x7c766d6b67 57 (P 0x7d7a) (B 0x8c8b887a736e 66 D (K 0)))],[(P 0x8ca69c85807871706f6b6a666462),(P 0x888582807a767471706e6c6a),(P 0x7f78767471706e6d),(P 0x807f7c7674),(B 0x847f7167625c5b 71 (P 0x7465615f) (B 0x88a98b898580766d655e 57 (P 0x6e) (P 0x6b)))]]

theorem checkHp0_p39_42 : checkHp0Cert (39) 0x120840200840904008821 42 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [47,57,66,71,77,80] hp0Cert_p39_42 = true := by rfl

def hp0Cert_p39_47 : List (List CertTree) :=
[]

theorem checkHp0_p39_47 : checkHp0Cert (39) 0x120840200840904008821 47 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [57,66,71,77,80] hp0Cert_p39_47 = true := by rfl

def hp0Cert_p39_57 : List (List CertTree) :=
[]

theorem checkHp0_p39_57 : checkHp0Cert (39) 0x120840200840904008821 57 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [66,71,77,80] hp0Cert_p39_57 = true := by rfl

def hp0Cert_p39_66 : List (List CertTree) :=
[]

theorem checkHp0_p39_66 : checkHp0Cert (39) 0x120840200840904008821 66 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [71,77,80] hp0Cert_p39_66 = true := by rfl

def hp0Cert_p39_71 : List (List CertTree) :=
[]

theorem checkHp0_p39_71 : checkHp0Cert (39) 0x120840200840904008821 71 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [77,80] hp0Cert_p39_71 = true := by rfl

def hp0Cert_p39_77 : List (List CertTree) :=
[]

theorem checkHp0_p39_77 : checkHp0Cert (39) 0x120840200840904008821 77 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [80] hp0Cert_p39_77 = true := by rfl

def hp0Cert_p39_80 : List (List CertTree) :=
[]

theorem checkHp0_p39_80 : checkHp0Cert (39) 0x120840200840904008821 80 (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) [] hp0Cert_p39_80 = true := by rfl

def treeCert_p39 : List (List (List CertTree)) := [hp0Cert_p39_0,hp0Cert_p39_5,hp0Cert_p39_11,hp0Cert_p39_15,hp0Cert_p39_26,hp0Cert_p39_32,hp0Cert_p39_35,hp0Cert_p39_42,hp0Cert_p39_47,hp0Cert_p39_57,hp0Cert_p39_66,hp0Cert_p39_71,hp0Cert_p39_77,hp0Cert_p39_80]

theorem checkTree_p39 : checkForSCert (39) (inExtraK0 (39)) (inExtra (39)) (inLoss (39)) treeCert_p39 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(39 : Int))) = 0x120840200840904008821 := by rfl
  have hA : (Nat.land 0x120840200840904008821 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x120840200840904008821 = [0,5,11,15,26,32,35,42,47,57,66,71,77,80] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p39
  refine checkForSCertLoop_cons checkHp0_p39_0 ?_
  refine checkForSCertLoop_cons checkHp0_p39_5 ?_
  refine checkForSCertLoop_cons checkHp0_p39_11 ?_
  refine checkForSCertLoop_cons checkHp0_p39_15 ?_
  refine checkForSCertLoop_cons checkHp0_p39_26 ?_
  refine checkForSCertLoop_cons checkHp0_p39_32 ?_
  refine checkForSCertLoop_cons checkHp0_p39_35 ?_
  refine checkForSCertLoop_cons checkHp0_p39_42 ?_
  refine checkForSCertLoop_cons checkHp0_p39_47 ?_
  refine checkForSCertLoop_cons checkHp0_p39_57 ?_
  refine checkForSCertLoop_cons checkHp0_p39_66 ?_
  refine checkForSCertLoop_cons checkHp0_p39_71 ?_
  refine checkForSCertLoop_cons checkHp0_p39_77 ?_
  refine checkForSCertLoop_cons checkHp0_p39_80 ?_
  rfl

def treeCert_p41 : List (List (List CertTree)) :=
[[[],[(P 0x8482817f7e7c)],[(P 0x857f7e7c78706f6661605e)],[(P 0x69b8a99d978b88817f7c73706d6a6664615e5b),(B 0x9c827c706a64615e5b 30 (P 0x8a8887756c60) (P 0x9a978d8b88877e756f6c60))],[(B 0xa9817c706f6a6664 30 (P 0x6c69) (X 0x7e7669 LeafCert.inExtraK0)),(P 0x6c6a),(B 0xa9a585817f7c706f6a6664 30 (P 0x69) (X 0 LeafCert.inExtraK0)),(B 0x7c6f6d6a6966 30 (P 0x7b70) (P 0x8a857e))],[(B 0x846d645e5b5a5554 39 (P 0x82817f7e6f665d) (B 0xa97fb8b1a8817e7c756c 30 (X 0x61 LeafCert.inExtraK0) (P 0x7661))),(B 0xae8a7b73615e5a 24 (P 0x76726f6963) (P 0x76726f6963)),(P 0x73),(B 0x846d645e5b5a5554 39 (P 0x736f665d) (B 0x87a9968d8b817e756660 30 D (K 0))),(B 0x6663 30 (P 0x857c7673706f) (P 0x78aba98d8a7e766f))]],[[],[(P 0x8d8a888785817f7e7b787572706f6d6c)],[(B 0x8a88857f7c7b73706d6a6664615b5a 39 (X 0x847e78756f5d LeafCert.inExtraK0) (P 0x847e78726f60)),(P 0x9c8d8b8784827e7c757372)],[(P 0x8a827e7c7b7675706f6d6a),(B 0x6d6a64615a58514f4e4c 30 (P 0xa9a39d9a978d8b8a8887857f7c7b73705d) (B 0x88857f7e73706f69574b 39 (P 0x787572) (P 0x7c787572)))],[(B 0xb58a7b645e5b5a 54 (B 0x76756f 39 (P 0x857f78706d6a) (B 0x9c948d887c7873 51 D (X 0 LeafCert.inExtraK0))) (P 0x8887b1aba882766f)),(P 0x7e7c787573706d6c6a67666463605e5b5a5755),(P 0x7e7c787573706d6c6a676664605e5b5a5755),(B 0xa97eb1ac877b76737066645e5d5a585755 51 (P 0x7f7c786d) (P 0x9c908d88))]],[],[],[],[],[]]

theorem checkTree_p41 : checkForSCert (41) (inExtraK0 (41)) (inExtra (41)) (inLoss (41)) treeCert_p41 = true := by rfl

end Gk04
