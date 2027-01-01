import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p24_2_15 : List CertTree :=
[(P 0x817f7b)]

theorem checkHp1_p24_2_15 : checkKAll (24) (41) 2 15 (Nat.land 0x904201800204840844008824 (rangeMask 2 15)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_15 = true := by rfl

def hp1Cert_p24_2_30 : List CertTree :=
[(P 0x76),(P 0x7b767573706c)]

theorem checkHp1_p24_2_30 : checkKAll (24) (56) 2 30 (Nat.land 0x904201800204840844008824 (rangeMask 2 30)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_30 = true := by rfl

def hp1Cert_p24_2_35 : List CertTree :=
[(B 0x7f74736f6b6a 15 (P 0x71) D),(P 0x75),(P 0x7d7873)]

theorem checkHp1_p24_2_35 : checkKAll (24) (61) 2 35 (Nat.land 0x904201800204840844008824 (rangeMask 2 35)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_35 = true := by rfl

def hp1Cert_p24_2_42 : List CertTree :=
[(B 0x73726f 11 (P 0x6a66646361) (B 0xaa816d63 15 (P 0x7574716e6a) (B 0xa97f6a 30 D (B 0 35 (K 0x64) (K 0x64))))),(P 0x7e756f),(P 0x757471706f6d6c6a),(P 0x7672706f),(B 0x817e736f6b 15 (P 0x6e6d6a67) (B 0x6d67 30 (P 0x66) (X 0x6c (LeafCert.neither [11,14] [] [11,14] [[(11,1),(17,1),(44,1),(50,1),(51,1),(57,1)],[(14,1),(47,1),(54,1)]] 0x24c900000024800 1 []))))]

theorem checkHp1_p24_2_42 : checkKAll (24) (68) 2 42 (Nat.land 0x904201800204840844008824 (rangeMask 2 42)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 42)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_42 = true := by rfl

def hp1Cert_p24_2_47 : List CertTree :=
[(B 0x7673716d68635f 11 (P 0x6461) (B 0x61 15 (P 0x65) (B 0 42 (B 0x5d 30 D (B 0 35 D (K 0))) D))),(P 0x73706c6a6867),(B 0x81716f6d6c6867605f 11 (P 0x61) (B 0 15 (P 0x65) (B 0 30 D (B 0 35 D (K 0)))))]

theorem checkHp1_p24_2_47 : checkKAll (24) (73) 2 47 (Nat.land 0x904201800204840844008824 (rangeMask 2 47)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_47 = true := by rfl

def hp1Cert_p24_2_50 : List CertTree :=
[(B 0x5c58 11 D (P 0x7f706c6a6563605b)),(P 0xa39d7f7a73706e6564615d5c5a),(P 0x75737170),(B 0x7a72645c 30 (P 0x6e6660) (B 0x6f6e6c 5 (P 0x837665605d) (B 0x605d 15 (P 0x5f) (B 0x65 35 D (B 0x67 11 D (K 0)))))),(B 0x71685c 11 D (P 0x7f7d6d605b))]

theorem checkHp1_p24_2_50 : checkKAll (24) (76) 2 50 (Nat.land 0x904201800204840844008824 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_50 = true := by rfl

def hp1Cert_p24_2_57 : List CertTree :=
[(B 0x6351 11 D (B 0x5e5b54 30 (P 0x706c6660) (B 0xaa817270 42 (P 0x5a) (P 0x7f7e6f6a5d)))),(P 0x75736e6a6564635e5d),(P 0x807d715f5e5d5b),(B 0x64635d5c 42 (P 0x7a6f6e5a) (B 0x817a6f60 15 (P 0x5f5e58) D))]

theorem checkHp1_p24_2_57 : checkKAll (24) (83) 2 57 (Nat.land 0x904201800204840844008824 (rangeMask 2 57)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 57)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_57 = true := by rfl

def hp1Cert_p24_2_71 : List CertTree :=
[(B 0x6849474342 11 (P 0x644f4b) (P 0xa37f706b5b51504c46)),(P 0x7365a97f75706a6664635b5a59524f4b4947464342),(P 0x7571615d5a5552),(P 0x6664605f),(B 0x7e6f65605d 35 (K 0x615e) (K 0x615e)),(B 0x6d5d5855 42 (B 0x7e6f605a 30 (P 0x5f59) (B 0x59 35 D (K 0x5e))) D),(B 0x5d5551504f 42 (P 0x65615a58) D)]

theorem checkHp1_p24_2_71 : checkKAll (24) (97) 2 71 (Nat.land 0x904201800204840844008824 (rangeMask 2 71)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 71)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_71 = true := by rfl

def hp1Cert_p24_2_72 : List CertTree :=
[(B 0x544c464342 11 (P 0x696663615d5b5a585251) (B 0x5b514f45 15 (P 0x7574716d635f5e5653) (B 0xa7a09a7549 50 (P 0x726052) (P 0x7f52)))),(B 0x75696663615d5a585251 47 (P 0x5f) (P 0x7c)),(P 0x757164615f5d5a5654534f4e4c),(P 0x666362605e),(B 0x766e6a 35 (K 0xa3817e7b61) (K 0x827e7b615d)),(B 0x5c54 42 (B 0xa67a6a5a 35 (P 0x61) (B 0x80735d 30 (P 0x5e58) (B 0x58 47 (P 0x55) (K 0)))) D),(P 0x6461),(B 0x68474342 57 (P 0x747065615d59584b) (B 0x514e 11 (P 0x655b5a59584b) (B 0x70 30 (P 0xaba99c837d7c6c666259) (B 0x837c59 15 (P 0x655e5d5a584a) (B 0x744f 42 (B 0x7e6e655a 5 (P 0x453f) (B 0x3f 35 (B 0x615d 50 D (K 0x52)) (B 0x615d 50 (K 0x5852) (K 0x5852)))) D)))))]

theorem checkHp1_p24_2_72 : checkKAll (24) (98) 2 72 (Nat.land 0x904201800204840844008824 (rangeMask 2 72)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 72)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_72 = true := by rfl

def hp1Cert_p24_2_81 : List CertTree :=
[(B 0x6f57514e4c4b48433937 72 (P 0x63605e5d5a5854) (B 0x6c493f 15 (P 0xc475674a) (B 0x7567 47 (B 0x837f605e58403d 30 (P 0x4f) (P 0x7d)) (P 0x7f6058)))),(P 0x756c635d5b5a58575452514f4c4b4948),(P 0x655d5b5a),(P 0x66595751),(P 0x74675e5d57),(P 0x605d5b),(P 0xa78f8067655e5c5857),(P 0x786b69686460575551504b4948474543),(P 0x7e75635d5b5a58575452514f4c4b4948)]

theorem checkHp1_p24_2_81 : checkKAll (24) (107) 2 81 (Nat.land 0x904201800204840844008824 (rangeMask 2 81)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 81)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 81)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_81 = true := by rfl

def hp1Cert_p24_2_86 : List CertTree :=
[(B 0x5c584e4a493a38 15 (P 0x5f5956535150) (B 0x5956 42 (P 0x7a716b) D)),(B 0x7f665c5b5a564b4a49464342413d3c383433 71 (P 0x4037) (B 0x615e5237 50 (P 0xb57367) (P 0x7c73674c))),(P 0x75715a5956534c4b4946),(B 0x6d5a595652514b4a 42 (P 0x5c50) D),(P 0x615b5a595856555251),(P 0x7c67645e5a59565251),(P 0x65635e595652),(B 0x7f6d615e5a595655514f4b4a46434241403c38 35 (P 0x76) (P 0x6449)),(B 0x655a5956544f4c4a4946 30 (P 0x50) (P 0x745e)),(P 0x6b635c5a59575652514c)]

theorem checkHp1_p24_2_86 : checkKAll (24) (112) 2 86 (Nat.land 0x904201800204840844008824 (rangeMask 2 86)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 86)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_86 = true := by rfl

def hp1Cert_p24_2_92 : List CertTree :=
[(B 0x3b3732 11 (P 0x67ad705b535150) (B 0x45 86 (P 0xa6675c5b5553525150312e) (B 0x5346432e 81 (P 0x776f57514e4b4833) (B 0xb6705b4f33 47 (P 0x7f746f6a65605e564c403d) (P 0xa967bab5b07f))))),(B 0x61b470665f5b55504f4c4b49 47 (P 0x73) (P 0x7c)),(P 0x5a59),(P 0x6665605e5956514f4c46),(P 0x615e5653514f4c),(P 0x5a5653),(P 0x5f5e53514f4c),(B 0x5653514f4c46434240 42 (P 0x6f5a50) D),(B 0x785653514f4c46434240 30 (P 0xab836e6644) (P 0x836e44)),(P 0x775753514c4b4846433b3a34),(B 0x4a463b3a3432 81 (P 0x5756545351503933) (B 0x534033 15 (P 0x5a5956515035) (B 0x564f 42 (B 0x7e715a 71 D (B 0x6543 11 D (B 0x4c3d 30 (P 0x44) (B 0x745e 47 (P 0x5b) (B 0 57 D (B 0 35 (B 0x49 50 D (B 0 72 (X 0x3c LeafCert.inExtraK0) (X 0x3c LeafCert.inExtraK0))) (B 0x49 50 (B 0x52 72 (X 0x3c LeafCert.inExtraK0) (X 0x3c LeafCert.inExtraK0)) (B 0x52 72 (X 0x3c LeafCert.inExtraK0) (X 0x3c LeafCert.inExtraK0))))))))) D)))]

theorem checkHp1_p24_2_92 : checkKAll (24) (118) 2 92 (Nat.land 0x904201800204840844008824 (rangeMask 2 92)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_92 = true := by rfl

def hp1Cert_p24_2_95 : List CertTree :=
[(B 0x433d3a38372f2b2a 15 (P 0x71645f5958565351504d4b353332) (B 0x5340 42 (B 0x504d 72 (P 0x716b60423f3c) (B 0xbb81716ed7c9c4bf7a5d423f 11 (P 0x666149) (B 0 30 D (B 0 50 (P 0x7d) (B 0 57 (P 0x4e) (B 0 81 (P 0x36) (B 0 86 (P 0x31) (B 0 35 (B 0x49 47 D (K 0)) (B 0x49 47 (K 0x55) (K 0x55)))))))))) D)),(B 0xc4706b5c52504d4b43413c383733312f2a 5 (P 0x5e5b53) (P 0x736d6a5349403d3a2b)),(P 0x5a59),(P 0x7874686662605953514342),(B 0xa96d625b51 5 (P 0xa3826a6056534f) (B 0x97826a534d4c 42 (B 0x50 47 D (B 0 50 (P 0x55) (B 0 57 (P 0x4e) (K 0)))) D)),(B 0x74716e655f5a 11 (P 0x5952) (B 0 5 (P 0x5653) (B 0x5b5350 50 (P 0x7d) (B 0 47 (K 0x55) (K 0x55))))),(P 0x5c51),(P 0x6b545143423d),(B 0xcdc7847757514b483837 5 (P 0x4e4d4c36) (B 0x6f53504c49 30 (P 0x66625941) (P 0x7471625841))),(B 0x5c524d4342413c38373433312f2a 47 (P 0x61514b463dd0b57f7c59) (B 0xad7061514b463dd07f 5 (P 0x645b) (P 0x7c645e55))),(B 0x433d3a38372f2b2a 81 (P 0x95776f57514b3633) (B 0x4033 30 (P 0x4fbfbebab0686662514441) (B 0x6241 72 (P 0xbdbab0ad786b6051423f3c) (B 0x423c 57 (P 0x6f6c51504e4d4b) (B 0x51 15 (P 0x5a595653504d3532) (B 0x53 42 (B 0xc1be74716e5d5a4d 86 D (P 0x564f)) D))))))]

theorem checkHp1_p24_2_95 : checkKAll (24) (121) 2 95 (Nat.land 0x904201800204840844008824 (rangeMask 2 95)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 95)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_2_95 = true := by rfl

def hp0Cert_p24_2 : List (List CertTree) := [hp1Cert_p24_2_15,hp1Cert_p24_2_30,hp1Cert_p24_2_35,hp1Cert_p24_2_42,hp1Cert_p24_2_47,hp1Cert_p24_2_50,hp1Cert_p24_2_57,hp1Cert_p24_2_71,hp1Cert_p24_2_72,hp1Cert_p24_2_81,hp1Cert_p24_2_86,hp1Cert_p24_2_92,hp1Cert_p24_2_95]

theorem checkHp0_p24_2 : checkHp0Cert (24) 0x904201800204840844008824 2 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [5,11,15,26,30,35,42,47,50,57,71,72,81,86,92,95] hp0Cert_p24_2 = true := by
  unfold hp0Cert_p24_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_15 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_2_95 ?_
  rfl

def hp1Cert_p24_5_15 : List CertTree :=
[(P 0x7e)]

theorem checkHp1_p24_5_15 : checkKAll (24) (44) 5 15 (Nat.land 0x904201800204840844008824 (rangeMask 5 15)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_15 = true := by rfl

def hp1Cert_p24_5_26 : List CertTree :=
[(P 0x75)]

theorem checkHp1_p24_5_26 : checkKAll (24) (55) 5 26 (Nat.land 0x904201800204840844008824 (rangeMask 5 26)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (peelOutside (55) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 26)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_26 = true := by rfl

def hp1Cert_p24_5_30 : List CertTree :=
[(P 0x81807675706f6a6964),(P 0x71706c6a69)]

theorem checkHp1_p24_5_30 : checkKAll (24) (59) 5 30 (Nat.land 0x904201800204840844008824 (rangeMask 5 30)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_30 = true := by rfl

def hp1Cert_p24_5_35 : List CertTree :=
[]

theorem checkHp1_p24_5_35 : checkKAll (24) (64) 5 35 (Nat.land 0x904201800204840844008824 (rangeMask 5 35)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_35 = true := by rfl

def hp1Cert_p24_5_42 : List CertTree :=
[(B 0x7e6f6a6664 30 (P 0x7b7675) (B 0x757069 15 (P 0x7167) (B 0x67 26 D (X 0 LeafCert.inExtraK0)))),(P 0x7472716f6e6a),(P 0x7372706f),(P 0x7573706f6a),(B 0x82a19492817e6f6b 15 (P 0x6a) (B 0 26 (P 0x70) (B 0 30 D (K 0))))]

theorem checkHp1_p24_5_42 : checkKAll (24) (71) 5 42 (Nat.land 0x904201800204840844008824 (rangeMask 5 42)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 42)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_42 = true := by rfl

def hp1Cert_p24_5_47 : List CertTree :=
[(P 0x76706f),(P 0x81806d6865646360),(B 0x76716f6d69686463 11 (P 0x61) (B 0 15 (P 0x65) (B 0 26 (P 0x75) (B 0 30 D (B 0 35 D (K 0))))))]

theorem checkHp1_p24_5_47 : checkKAll (24) (76) 5 47 (Nat.land 0x904201800204840844008824 (rangeMask 5 47)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_47 = true := by rfl

def hp1Cert_p24_5_50 : List CertTree :=
[(B 0x706a6361605c5b5854 15 (P 0x5f) (B 0x6f6d6765 42 (B 0x5d 30 (P 0x69) (X 0 LeafCert.inExtraK0)) D)),(P 0x7a726f6a65636160),(B 0x71685c 11 (P 0x8e7d706a66646361) (P 0x7f7d6d63615b))]

theorem checkHp1_p24_5_50 : checkKAll (24) (79) 5 50 (Nat.land 0x904201800204840844008824 (rangeMask 5 50)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_50 = true := by rfl

def hp1Cert_p24_5_57 : List CertTree :=
[(B 0x83726f6c66605b5a 30 (P 0x67) (B 0x75 15 (P 0x845f5e) (B 0x5e 42 D D))),(P 0x6c),(B 0xa084756f 15 (P 0x7d7876) D),(P 0x69),(P 0x726f6c6b),(P 0x7a76726f6c67),(P 0x6c),(B 0x63605e5c5b5a 35 (P 0x7d6e6c64) (P 0x769c90816c))]

theorem checkHp1_p24_5_57 : checkKAll (24) (86) 5 57 (Nat.land 0x904201800204840844008824 (rangeMask 5 57)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 57)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_57 = true := by rfl

def hp1Cert_p24_5_71 : List CertTree :=
[(B 0x6654524947 26 (P 0x7372706a635a554c) (B 0x706a635b 15 (P 0x56554a) (B 0x50 42 (B 0xbe9b7e715d 30 (P 0x59) (B 0 57 D (B 0 50 (X 0x55 LeafCert.inExtraK0) (X 0x55 LeafCert.inExtraK0)))) D))),(P 0x6d6b6a6361605b),(P 0x6f6b67635b),(P 0x656360),(P 0x6d6b6a6361605b),(P 0xa5746f61605b5a545250)]

theorem checkHp1_p24_5_71 : checkKAll (24) (100) 5 71 (Nat.land 0x904201800204840844008824 (rangeMask 5 71)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 71)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_71 = true := by rfl

def hp1Cert_p24_5_72 : List CertTree :=
[(B 0x66605b52514c4b46 26 (P 0x64615d58) (B 0x7e7054 15 (P 0x534f49) (B 0x4f49 30 (P 0x5e) (B 0x75 42 (B 0x5d 47 (P 0x58) (B 0xa769 57 D (B 0 50 (X 0x55 LeafCert.inExtraK0) (X 0x55 LeafCert.inExtraK0)))) D)))),(P 0x5351504f4c4b),(P 0x736f6c6a63605b55),(P 0x6963605f5b),(P 0x6a646360),(P 0x6963605f5b),(P 0x6c6563605c5b),(B 0x6f6c605e5d58 42 (B 0x7263 35 (P 0x81) (P 0x64)) D),(B 0x6f6860514742 15 (P 0x5f5e5d4a49) (B 0x4f49 42 (B 0xa5716b 11 (B 0x634b4645 26 D (B 0x6a5b 30 (P 0x58) (B 0 57 D (B 0 50 (X 0x55 LeafCert.inExtraK0) (X 0x55 LeafCert.inExtraK0))))) (P 0x837b5b4b4645)) D))]

theorem checkHp1_p24_5_72 : checkKAll (24) (101) 5 72 (Nat.land 0x904201800204840844008824 (rangeMask 5 72)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 72)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_72 = true := by rfl

def hp1Cert_p24_5_81 : List CertTree :=
[(B 0xaf7561605a57524e 26 D (P 0x6a69)),(P 0x604a49484642),(B 0x84756f6361574e4c 15 (P 0x6a5e55) (P 0x736a55)),(P 0x6f6a6968615a57),(P 0xa08d817e726964615a57),(P 0x615e5d),(P 0x696157),(B 0x6f61605a57504e4c49484642 26 (P 0x73706a63554b) (P 0x786a4b)),(P 0x6f6c6361605d5a58575554)]

theorem checkHp1_p24_5_81 : checkKAll (24) (110) 5 81 (Nat.land 0x904201800204840844008824 (rangeMask 5 81)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 81)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 81)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_81 = true := by rfl

def hp1Cert_p24_5_86 : List CertTree :=
[(P 0x6a61605c5b56),(P 0x605f5c5b),(P 0x5e5c),(B 0x5e5c5956 42 (P 0x6b) D),(P 0x655e5d5c5956),(P 0x6f605c56)]

theorem checkHp1_p24_5_86 : checkKAll (24) (115) 5 86 (Nat.land 0x904201800204840844008824 (rangeMask 5 86)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (peelOutside (115) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 86)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_86 = true := by rfl

def hp1Cert_p24_5_92 : List CertTree :=
[(P 0x826d635ebbb6ad706658554e49464544403f),(B 0xba8458534e4a4945403f3b373635 11 (P 0x605f5c595655) (B 0x6359564f4c 42 (P 0x7e6e554d) (B 0x71 57 (P 0x6055544b) (P 0x7560)))),(B 0x8453453f 42 (P 0x786ba572715d504d) D),(B 0x686245 11 (P 0x5d585655544a4946) (P 0xa183755b56544f46)),(B 0x56544f46453f 42 (P 0x5d5c5351504d44) D),(B 0x74716e5d5351504e4d45 11 (B 0x5c5b 26 D (B 0 47 (P 0x7d) (B 0 50 (X 0x55 LeafCert.inExtraK0) (X 0x55 LeafCert.inExtraK0)))) (P 0x56)),(B 0xbb836f6c5f53 42 D D),(B 0x7f53453f 11 D (B 0x5b56544f4c 42 (P 0x65615d504d) D)),(B 0x6053 42 (B 0 35 (P 0xc1ac7e6f635d56504f4c4b4645) (B 0x49 11 (B 0x7e635c5b56524f4b4a4645 26 D (B 0 30 (P 0x44) (B 0 47 (P 0x6f) (B 0 57 D (B 0 71 D (B 0 50 (X 0x55 LeafCert.inExtraK0) (X 0x55 LeafCert.inExtraK0))))))) (P 0x7b6f5d5b56504f4c4b4645))) D),(P 0x95776f57534e48423b37),(P 0xac706560585655525043403f)]

theorem checkHp1_p24_5_92 : checkKAll (24) (121) 5 92 (Nat.land 0x904201800204840844008824 (rangeMask 5 92)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 92)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 92)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_92 = true := by rfl

def hp1Cert_p24_5_95 : List CertTree :=
[(B 0x664e4d494541 72 (P 0x5bb7605d51) (B 0xae5d 15 (P 0x5b535044) (B 0 42 (P 0xafa9a5817a716b) D))),(P 0x7471655c565553),(B 0xb7998475614f4c4540 42 (P 0x72706a67625e5b55504d) D),(P 0xad74696563625b54534f4c494544),(B 0x636254534f4c 42 (B 0x7e7a716b504d 50 (P 0x7d58) (B 0x58 47 D (B 0 57 (P 0x51) (K 0)))) D),(B 0x9b7e7a716b5d53504f 50 (P 0x7d) (B 0 57 (P 0x51) (B 0 47 (K 0x55) (K 0x55)))),(B 0x6f63605b545351504f4c49454240 42 (B 0x6b4d 57 (P 0x4e) (B 0x7b72 30 (P 0x41) (B 0 35 (P 0x46) (B 0 47 (P 0x52) (B 0 50 D (K 0)))))) D),(B 0x716f615c5a5753504e4c4948403a3938 30 (P 0x41) (P 0x7469)),(B 0x5c524f4e4d4c4543413f3d3a3836 15 (P 0x6056535035) (B 0x5953 42 (P 0x6d6b5e50) D)),(B 0x3a38372f2d 81 (P 0x75bdb6b2aa776f574e3936) (B 0x36 15 (B 0x585654504e4d32 26 (P 0x7c75615e) (P 0xa674615e)) (B 0x53 42 (B 0x4d 11 (P 0x6d58baa9a5a3997566544b452e) (B 0x50452e 72 (B 0xbe716f6b603f 26 D (P 0xa37e615b403d)) (P 0x9d96807e715d3f))) D)))]

theorem checkHp1_p24_5_95 : checkKAll (24) (124) 5 95 (Nat.land 0x904201800204840844008824 (rangeMask 5 95)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 95)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 95)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_5_95 = true := by rfl

def hp0Cert_p24_5 : List (List CertTree) := [hp1Cert_p24_5_15,hp1Cert_p24_5_26,hp1Cert_p24_5_30,hp1Cert_p24_5_35,hp1Cert_p24_5_42,hp1Cert_p24_5_47,hp1Cert_p24_5_50,hp1Cert_p24_5_57,hp1Cert_p24_5_71,hp1Cert_p24_5_72,hp1Cert_p24_5_81,hp1Cert_p24_5_86,hp1Cert_p24_5_92,hp1Cert_p24_5_95]

theorem checkHp0_p24_5 : checkHp0Cert (24) 0x904201800204840844008824 5 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [11,15,26,30,35,42,47,50,57,71,72,81,86,92,95] hp0Cert_p24_5 = true := by
  unfold hp0Cert_p24_5
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_5_95 ?_
  rfl

def hp1Cert_p24_11_15 : List CertTree :=
[]

theorem checkHp1_p24_11_15 : checkKAll (24) (50) 11 15 (Nat.land 0x904201800204840844008824 (rangeMask 11 15)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 15)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_15 = true := by rfl

def hp1Cert_p24_11_26 : List CertTree :=
[(P 0x7b)]

theorem checkHp1_p24_11_26 : checkKAll (24) (61) 11 26 (Nat.land 0x904201800204840844008824 (rangeMask 11 26)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 26)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_26 = true := by rfl

def hp1Cert_p24_11_30 : List CertTree :=
[(P 0x7170)]

theorem checkHp1_p24_11_30 : checkKAll (24) (65) 11 30 (Nat.land 0x904201800204840844008824 (rangeMask 11 30)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 30)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 30)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_30 = true := by rfl

def hp1Cert_p24_11_42 : List CertTree :=
[(P 0x7e71706f),(P 0x72706f6d6c696664),(P 0x766761)]

theorem checkHp1_p24_11_42 : checkKAll (24) (77) 11 42 (Nat.land 0x904201800204840844008824 (rangeMask 11 42)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 42)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_42 = true := by rfl

def hp1Cert_p24_11_47 : List CertTree :=
[(P 0x8382807c766d6867666361),(P 0x73716f696866615f5b58)]

theorem checkHp1_p24_11_47 : checkKAll (24) (82) 11 47 (Nat.land 0x904201800204840844008824 (rangeMask 11 47)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 47)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_47 = true := by rfl

def hp1Cert_p24_11_50 : List CertTree :=
[(P 0x7e7a71706766),(P 0x7a706e6d6b6966656463615d5c5b5855),(B 0x92827f7d71706a68666463615c5b5a55 15 (P 0x50) (B 0 42 (P 0x54) D))]

theorem checkHp1_p24_11_50 : checkKAll (24) (85) 11 50 (Nat.land 0x904201800204840844008824 (rangeMask 11 50)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 50)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_50 = true := by rfl

def hp1Cert_p24_11_57 : List CertTree :=
[(P 0x827b736f6c6a6660),(P 0x6f),(P 0x736f6d6c6a696664615e5d5b5a55),(B 0x7e7d72716c6a6866615d5b5a555251 42 (P 0x6e) D),(B 0x9d95817a6c66615e5d5c5b5a55514e 42 (P 0x6454) D)]

theorem checkHp1_p24_11_57 : checkKAll (24) (92) 11 57 (Nat.land 0x904201800204840844008824 (rangeMask 11 57)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 57)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_57 = true := by rfl

def hp1Cert_p24_11_71 : List CertTree :=
[(P 0x7e7166646356545352),(B 0x7f7066635e5b5a59545250 42 (P 0x6c69615d) D),(P 0x69),(P 0x6d66656463),(P 0x967b6f666564605e5d)]

theorem checkHp1_p24_11_71 : checkKAll (24) (106) 11 71 (Nat.land 0x904201800204840844008824 (rangeMask 11 71)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 71)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_71 = true := by rfl

def hp1Cert_p24_11_72 : List CertTree :=
[(P 0x846c676663605d5b55535251),(B 0x817f7c78726d6966635e5a58554f4e4b45 42 (P 0x51) D),(B 0x6e6d6865635e5d59584f4e4b 42 (P 0x5251) D),(P 0x6f6e6d6c6a696665635d5b5852),(P 0x6f6866574f4e),(P 0x6c666563),(P 0x7f7c7a787572696663615e554f4e4b45),(P 0x9f837f7e746c666463605d5852514e)]

theorem checkHp1_p24_11_72 : checkKAll (24) (107) 11 72 (Nat.land 0x904201800204840844008824 (rangeMask 11 72)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 72)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_72 = true := by rfl

def hp1Cert_p24_11_81 : List CertTree :=
[(P 0x6665615f),(B 0xb67fafa7a0726f665e5a5755524f 30 (P 0x5850) (P 0x7c74)),(P 0x7574706b6665615b5a59575250),(B 0xbba7756f6c665a585754524e48 26 (P 0x554c) (P 0x7a73725b4c))]

theorem checkHp1_p24_11_81 : checkKAll (24) (116) 11 81 (Nat.land 0x904201800204840844008824 (rangeMask 11 81)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 81)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_81 = true := by rfl

def hp1Cert_p24_11_86 : List CertTree :=
[(P 0x69b0acab846766595856555352454443),(B 0xca7c6d6a5e5c5a595654524b4a4543413d3c37 42 (P 0x615f5544) D),(P 0xad69b0837d7875686563625654524b4a45433d3c3b),(P 0x635f),(B 0x726f5d5a595655524e4a 42 (P 0x47) D),(B 0xcabb706a5e5c5b5a5956544b4a474543413d3c37 42 (P 0x7c716e6b50) D),(B 0x786359564f4e4b4a4541403f3d36 42 (P 0x5c555244) D),(P 0x7a75706b65615c5b5a59575655524c4a)]

theorem checkHp1_p24_11_86 : checkKAll (24) (121) 11 86 (Nat.land 0x904201800204840844008824 (rangeMask 11 86)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 86)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_86 = true := by rfl

def hp1Cert_p24_11_92 : List CertTree :=
[(B 0xb1b06654534f4b4a49453c3b3a3733 81 (P 0x5739) (P 0x836963)),(P 0xbe8e7f6d69675e5a58565554534f4b49464544),(P 0x69625f5b5a58565554),(P 0x5f5b),(P 0x70675856555453)]

theorem checkHp1_p24_11_92 : checkKAll (24) (127) 11 92 (Nat.land 0x904201800204840844008824 (rangeMask 11 92)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 92)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_92 = true := by rfl

def hp1Cert_p24_11_95 : List CertTree :=
[(P 0x6665615c545352),(P 0x6d64615b5a545352504f4d4b49464541403c3a38),(P 0x62615c5a),(B 0xb6715c59524d4b4946413c3a383433 42 (P 0x615e47) D),(B 0x664d4b 86 (P 0x6764615c58565452) (B 0x615c56524f 50 (P 0x6d64625e4c) (P 0x73625ebe6d)))]

theorem checkHp1_p24_11_95 : checkKAll (24) (130) 11 95 (Nat.land 0x904201800204840844008824 (rangeMask 11 95)) (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 11) (Nat.shiftLeft 1 95)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_11_95 = true := by rfl

def hp0Cert_p24_11 : List (List CertTree) := [hp1Cert_p24_11_15,hp1Cert_p24_11_26,hp1Cert_p24_11_30,hp1Cert_p24_11_42,hp1Cert_p24_11_47,hp1Cert_p24_11_50,hp1Cert_p24_11_57,hp1Cert_p24_11_71,hp1Cert_p24_11_72,hp1Cert_p24_11_81,hp1Cert_p24_11_86,hp1Cert_p24_11_92,hp1Cert_p24_11_95]

theorem checkHp0_p24_11 : checkHp0Cert (24) 0x904201800204840844008824 11 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [15,26,30,35,42,47,50,57,71,72,81,86,92,95] hp0Cert_p24_11 = true := by
  unfold hp0Cert_p24_11
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_26 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_30 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_11_95 ?_
  rfl

def hp1Cert_p24_15_26 : List CertTree :=
[]

theorem checkHp1_p24_15_26 : checkKAll (24) (65) 15 26 (Nat.land 0x904201800204840844008824 (rangeMask 15 26)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 26)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_26 = true := by rfl

def hp1Cert_p24_15_35 : List CertTree :=
[(P 0x63)]

theorem checkHp1_p24_15_35 : checkKAll (24) (74) 15 35 (Nat.land 0x904201800204840844008824 (rangeMask 15 35)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_35 = true := by rfl

def hp1Cert_p24_15_42 : List CertTree :=
[(P 0x7b)]

theorem checkHp1_p24_15_42 : checkKAll (24) (81) 15 42 (Nat.land 0x904201800204840844008824 (rangeMask 15 42)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_42 = true := by rfl

def hp1Cert_p24_15_47 : List CertTree :=
[(P 0x80787574726d),(P 0x7069605f),(P 0x6c6b6a68635f),(P 0x69686765)]

theorem checkHp1_p24_15_47 : checkKAll (24) (86) 15 47 (Nat.land 0x904201800204840844008824 (rangeMask 15 47)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 47)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 47)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_47 = true := by rfl

def hp1Cert_p24_15_50 : List CertTree :=
[(P 0x6c6a5d5c59),(P 0x6c6a5d5c59),(P 0x7a7372716f),(P 0x7d7a736d696865615f5c555352504f)]

theorem checkHp1_p24_15_50 : checkKAll (24) (89) 15 50 (Nat.land 0x904201800204840844008824 (rangeMask 15 50)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_50 = true := by rfl

def hp1Cert_p24_15_57 : List CertTree :=
[(P 0x7b736f6c6a)]

theorem checkHp1_p24_15_57 : checkKAll (24) (96) 15 57 (Nat.land 0x904201800204840844008824 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_57 = true := by rfl

def hp1Cert_p24_15_71 : List CertTree :=
[(P 0x78746e6d696765615f5856535250),(P 0x6e6867),(P 0x5453),(P 0x817a73686763615f5e5a585553504f),(B 0x7b6c6861 30 D (B 0x6e5f 35 (P 0x64) (P 0x74)))]

theorem checkHp1_p24_15_71 : checkKAll (24) (110) 15 71 (Nat.land 0x904201800204840844008824 (rangeMask 15 71)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 71)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_71 = true := by rfl

def hp1Cert_p24_15_72 : List CertTree :=
[(P 0x6e6764),(P 0x6c67),(P 0x836c6867605d56545351)]

theorem checkHp1_p24_15_72 : checkKAll (24) (111) 15 72 (Nat.land 0x904201800204840844008824 (rangeMask 15 72)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 72)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_72 = true := by rfl

def hp1Cert_p24_15_81 : List CertTree :=
[]

theorem checkHp1_p24_15_81 : checkKAll (24) (120) 15 81 (Nat.land 0x904201800204840844008824 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_81 = true := by rfl

def hp1Cert_p24_15_86 : List CertTree :=
[(P 0x837c786d5f5c59585655535250),(P 0x6e6a67635f595856),(P 0x675f),(P 0x6b5f),(P 0x837c786d5f5c59585655535250),(B 0x7b786c675d59565352 30 D (B 0x6e5f 50 (P 0x7365) (P 0x7a7365))),(P 0x65635f4b49)]

theorem checkHp1_p24_15_86 : checkKAll (24) (125) 15 86 (Nat.land 0x904201800204840844008824 (rangeMask 15 86)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 86)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 86)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_86 = true := by rfl

def hp1Cert_p24_15_92 : List CertTree :=
[(P 0x75746d69635b59585654534f4c4b4a4940),(B 0x755956534a4941 26 (P 0x63574f4c453d) (B 0x4c3d 47 (P 0x6e6d696760524b40) (P 0x837e7d7c76706967))),(P 0x7d7a7874716b68655f585653504f4c4a4947),(P 0x5f4840),(B 0xb45c59555350434140 42 (P 0x6aaba57a716b) (B 0x6b 30 (P 0x7a6e6758) (B 0x6e5f58 47 (P 0x6765) (P 0x9d70))))]

theorem checkHp1_p24_15_92 : checkKAll (24) (131) 15 92 (Nat.land 0x904201800204840844008824 (rangeMask 15 92)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 92)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 92)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_92 = true := by rfl

def hp1Cert_p24_15_95 : List CertTree :=
[(B 0x5c 30 D (P 0x5f)),(B 0x7465625f5c595653504f4d4c4a4944403d 42 (P 0x645246) (B 0x46 35 (P 0x5d3f) (B 0 50 (P 0x674e) (P 0x6c6758)))),(P 0x67),(P 0x605f59565352504f4d4c4a49),(B 0x62b584655c595653504d4c494443403d383735 30 (P 0x745f584f46) (B 0x5f4f46 57 (P 0x766f61) (P 0x837a61))),(B 0xbb8456504d4c4a3d 86 (B 0x5c59585552 30 (P 0x5f5b) (P 0xa9655f)) (P 0xa6746d5c5955))]

theorem checkHp1_p24_15_95 : checkKAll (24) (134) 15 95 (Nat.land 0x904201800204840844008824 (rangeMask 15 95)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 95)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 95)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_15_95 = true := by rfl

def hp0Cert_p24_15 : List (List CertTree) := [hp1Cert_p24_15_26,hp1Cert_p24_15_35,hp1Cert_p24_15_42,hp1Cert_p24_15_47,hp1Cert_p24_15_50,hp1Cert_p24_15_57,hp1Cert_p24_15_71,hp1Cert_p24_15_72,hp1Cert_p24_15_81,hp1Cert_p24_15_86,hp1Cert_p24_15_92,hp1Cert_p24_15_95]

theorem checkHp0_p24_15 : checkHp0Cert (24) 0x904201800204840844008824 15 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [26,30,35,42,47,50,57,71,72,81,86,92,95] hp0Cert_p24_15 = true := by
  unfold hp0Cert_p24_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_26 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_15_95 ?_
  rfl

def hp1Cert_p24_26_42 : List CertTree :=
[(P 0x7e7c786260),(K 0x7c7b78767572716f6d6c6b6a646361605e5d)]

theorem checkHp1_p24_26_42 : checkKAll (24) (92) 26 42 (Nat.land 0x904201800204840844008824 (rangeMask 26 42)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_42 = true := by rfl

def hp1Cert_p24_26_47 : List CertTree :=
[(P 0x9e7d78767271706e6d6a696361),(P 0x696865605f5a55)]

theorem checkHp1_p24_26_47 : checkKAll (24) (97) 26 47 (Nat.land 0x904201800204840844008824 (rangeMask 26 47)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 47)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_47 = true := by rfl

def hp1Cert_p24_26_57 : List CertTree :=
[(P 0x7e7c706f6a695351),(P 0x8d8b84838281807c78757263615d58544f4e),(P 0x6552),(P 0x7473706d6c6a6968676361605f5e5d57544f4e)]

theorem checkHp1_p24_26_57 : checkKAll (24) (107) 26 57 (Nat.land 0x904201800204840844008824 (rangeMask 26 57)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 57)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 57)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_57 = true := by rfl

def hp1Cert_p24_26_71 : List CertTree :=
[(P 0x827f7a786e6d6b6962615b5a),(B 0x73655447caac837f7c7876726d696867635958504f494643 42 (P 0x71) D),(P 0x7472716e6d6b6a686563615f5e5d5b5a59555452504f4d4b),(P 0x746f6d6c6a69685c59555453504f4e4b474543)]

theorem checkHp1_p24_26_71 : checkKAll (24) (121) 26 71 (Nat.land 0x904201800204840844008824 (rangeMask 26 71)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_71 = true := by rfl

def hp1Cert_p24_26_72 : List CertTree :=
[(B 0xad989784817f7c78746e68655e5a5958544f4e4c 42 (P 0x52) D),(B 0x847c78755a4c4240 42 (B 0xb9adac96827e7b7265615b545246 47 D (B 0x4f 57 (P 0x45) (K 0))) D),(B 0x9d827a7874726c6a6761605e5d5b5a585552514e4c 47 D (K 0x4f)),(P 0x7e7c7b7a78726c696763615e5d585554),(B 0x847f68615a5143423d3c 30 (P 0x583a) (P 0xa58d837e7c78706a6960))]

theorem checkHp1_p24_26_72 : checkKAll (24) (122) 26 72 (Nat.land 0x904201800204840844008824 (rangeMask 26 72)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_72 = true := by rfl

def hp1Cert_p24_26_81 : List CertTree :=
[(P 0x847f6e68676362615f5753),(P 0x74726f696763615e5d5b585755544f4c4b48),(P 0x9d99989284807f7a6f6e6b63615f5e57554d4c48),(P 0x7e7c7775706968615957554b484745),(P 0x8d84817b726f696763615e5d5b585755544c4b48)]

theorem checkHp1_p24_26_81 : checkKAll (24) (131) 26 81 (Nat.land 0x904201800204840844008824 (rangeMask 26 81)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 81)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_81 = true := by rfl

def hp1Cert_p24_26_86 : List CertTree :=
[(B 0x8368655c5a564c4a40 42 (P 0x5044) D),(B 0xbbac7c706d656463615c5b5a595654524b4a46 42 (P 0x44) D),(P 0x625e5d5c5a5956544f4e4c4a46),(P 0x7a706f6b6a6563615c5b5956)]

theorem checkHp1_p24_26_86 : checkKAll (24) (136) 26 86 (Nat.land 0x904201800204840844008824 (rangeMask 26 86)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_86 = true := by rfl

def hp1Cert_p24_26_92 : List CertTree :=
[(P 0x78726963b6b2b1aba39c8468625a4c),(B 0x6d67635f5b5a56 42 (P 0x5c) D),(B 0x615e5c5b5a585653 57 (P 0x5f) (P 0x98977a7463)),(P 0x7775746f63615f5e585756534c)]

theorem checkHp1_p24_26_92 : checkKAll (24) (142) 26 92 (Nat.land 0x904201800204840844008824 (rangeMask 26 92)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (peelOutside (142) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_92 = true := by rfl

def hp1Cert_p24_26_95 : List CertTree :=
[(B 0x7c68625e5a5955534942 42 (P 0x4d) D),(P 0x7c706d6462615c5b5a54534f4d4b49464241),(P 0x7874716e6562615b5a5553504f),(P 0x74716f6362615c5553504f),(P 0x7c6a6462615e5c5b5a5954534f4d4b49464241),(B 0x845a534c42 42 (B 0x7161504d 30 (P 0x5f41) (B 0xac656258 72 (P 0x7e7b6e6b) (P 0x786e6b))) D)]

theorem checkHp1_p24_26_95 : checkKAll (24) (145) 26 95 (Nat.land 0x904201800204840844008824 (rangeMask 26 95)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_26_95 = true := by rfl

def hp0Cert_p24_26 : List (List CertTree) := [hp1Cert_p24_26_42,hp1Cert_p24_26_47,hp1Cert_p24_26_57,hp1Cert_p24_26_71,hp1Cert_p24_26_72,hp1Cert_p24_26_81,hp1Cert_p24_26_86,hp1Cert_p24_26_92,hp1Cert_p24_26_95]

theorem checkHp0_p24_26 : checkHp0Cert (24) 0x904201800204840844008824 26 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [30,35,42,47,50,57,71,72,81,86,92,95] hp0Cert_p24_26 = true := by
  unfold hp0Cert_p24_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_47 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_26_95 ?_
  rfl

def hp0Cert_p24_30 : List (List CertTree) :=
[[(P 0x817e7d7c)],[(P 0x696765)],[(P 0x7d7c),(P 0x7c7a),(P 0x7874716e6d)],[(P 0x7d7c726f6d),(P 0x7674),(P 0x7b746f)],[(P 0x7d7c726b6a646362615f),(P 0x76716b6a)],[(P 0x7d7c75726d6a68656362605e5d59585351504e),(P 0x7674726a6865),(B 0x7c6b62605f 35 (P 0x7d726a635e5d) (P 0x8372635e5d))],[(B 0x686762615f5a57 42 (P 0x837e5b) D),(P 0x76746968676562615f),(P 0x7874726a696762615f5a)],[(P 0x756c68655e5d56544f4a4340),(B 0x68655e5b5652504f4a 50 (P 0x5a58534c) (P 0xa09f80765c)),(P 0x4240)],[(B 0x68624c 81 (P 0x77675f5a54) (B 0x54 86 (P 0x4a) (B 0x63564f 47 (P 0x615e5955) (P 0x7d7c6a55)))),(B 0x6b68625e5c5b56524c49 47 (P 0x55) (P 0x76716a)),(P 0x77726867625f5e5a56),(B 0xac846e68625f5856504c4a4944 42 (P 0x76746d6c) D)],[(B 0x7c68625e59534c4b49 42 (P 0x675d5b4d) D),(P 0x9f7c6f6865625f5e59534d4c49),(B 0x6865625e5c585553 42 (P 0x52) D),(B 0x84686259534c40 86 D (B 0x836d655e 35 (P 0x46) (B 0x7c49 42 (P 0x4d) D)))]]

theorem checkHp0_p24_30 : checkHp0Cert (24) 0x904201800204840844008824 30 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [35,42,47,50,57,71,72,81,86,92,95] hp0Cert_p24_30 = true := by rfl

def hp1Cert_p24_35_42 : List CertTree :=
[]

theorem checkHp1_p24_35_42 : checkKAll (24) (101) 35 42 (Nat.land 0x904201800204840844008824 (rangeMask 35 42)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 42)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_42 = true := by rfl

def hp1Cert_p24_35_47 : List CertTree :=
[(K 0x7e7d7c7b7673716f6e6c6a69686764635f5e)]

theorem checkHp1_p24_35_47 : checkKAll (24) (106) 35 47 (Nat.land 0x904201800204840844008824 (rangeMask 35 47)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 47)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 47)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_47 = true := by rfl

def hp1Cert_p24_35_50 : List CertTree :=
[(K 0x807d7b7a76736f6e6d6c6b67656463615f5e5d),(B 0x9782807f7e7d78767271706a6563615e5b4f 42 (K 0x5d5c) D)]

theorem checkHp1_p24_35_50 : checkKAll (24) (109) 35 50 (Nat.land 0x904201800204840844008824 (rangeMask 35 50)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 50)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_50 = true := by rfl

def hp1Cert_p24_35_57 : List CertTree :=
[(P 0x7b7a6b6a65),(P 0x78696857)]

theorem checkHp1_p24_35_57 : checkKAll (24) (116) 35 57 (Nat.land 0x904201800204840844008824 (rangeMask 35 57)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 57)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_57 = true := by rfl

def hp1Cert_p24_35_71 : List CertTree :=
[(B 0x6a68676563615e59585452504c4b49 50 (P 0x6d6b5c4f) (B 0x7b645d4f 57 (P 0x4e) (X 0x7a6c (LeafCert.neither [50,14] [(44,[(-14,1)])] [50,14] [[(44,1),(50,1),(51,1),(57,1),(80,1),(86,1)],[(14,1),(21,1),(44,-1),(51,-1),(57,-1),(86,-1),(87,1),(116,1)]] 0x410000020c100000000000 1 [(-14,3)]))))]

theorem checkHp1_p24_35_71 : checkKAll (24) (130) 35 71 (Nat.land 0x904201800204840844008824 (rangeMask 35 71)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (peelOutside (130) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 71)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_71 = true := by rfl

def hp1Cert_p24_35_72 : List CertTree :=
[(B 0x7e6d63605e52514f4d49 47 (B 0x808f8382817271706f695f4b 57 (P 0x5a) (B 0 50 (K 0x554e) (K 0x554e))) (B 0xa07b716e5f584b 50 (B 0x8281726c5c 57 (P 0x5d4e) (K 0x4e)) (B 0x826b5c 57 (P 0x6c5d4e) (X 0x724e (LeafCert.neither [14,44] [(51,[(-28,-1)])] [14,44] [[(14,1),(21,1),(51,1),(80,1),(87,1),(117,1)],[(44,1),(50,1),(51,1),(57,1),(81,1),(87,1)]] 0x820000020c100000000000 1 [(-28,3)]))))),(B 0x837c6867605e595851504c4b4942 42 (B 0x6a4d47 50 (P 0x635c4f) (B 0x4f 57 (P 0x4e) (X 0x72 (LeafCert.neither [14,87] [(80,[(-28,2),(-22,1),(-21,-1),(-20,1)]),(51,[(-28,-1),(-22,-1),(-21,1)]),(50,[(-28,1),(-22,1)]),(44,[(-28,1)])] [14,87] [[(14,1),(21,1),(44,-1),(57,-1),(81,-1),(86,-1),(116,1),(117,1)],[(44,1),(50,1),(51,1),(57,1),(80,1),(81,1),(86,1),(87,1)]] 0xc30000020c100000000000 1 [(-28,2)])))) D)]

theorem checkHp1_p24_35_72 : checkKAll (24) (131) 35 72 (Nat.land 0x904201800204840844008824 (rangeMask 35 72)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 72)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_72 = true := by rfl

def hp1Cert_p24_35_81 : List CertTree :=
[(P 0x7b71706f6e6b61)]

theorem checkHp1_p24_35_81 : checkKAll (24) (140) 35 81 (Nat.land 0x904201800204840844008824 (rangeMask 35 81)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 81)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_81 = true := by rfl

def hp1Cert_p24_35_86 : List CertTree :=
[(P 0x7b74716d6c675d)]

theorem checkHp1_p24_35_86 : checkKAll (24) (145) 35 86 (Nat.land 0x904201800204840844008824 (rangeMask 35 86)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (peelOutside (145) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 86)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_86 = true := by rfl

def hp1Cert_p24_35_92 : List CertTree :=
[(B 0x5c56504b46 81 (P 0x777471706f6b67545348) (B 0x6b63544f 47 (P 0x7873716f65645e55) (B 0x7e716a49 50 (B 0x7c7b4c 57 (P 0x6e65645f) (P 0x5853)) (P 0x9e7b6f4c)))),(B 0x675653 42 (B 0x715c50 71 D (B 0x6d655e 57 D (B 0x746b 47 (P 0x55) (B 0x7d 50 D (B 0 81 (P 0x54) (B 0 72 (X 0x5d LeafCert.inExtraK0) (X 0x5d LeafCert.inExtraK0))))))) D)]

theorem checkHp1_p24_35_92 : checkKAll (24) (151) 35 92 (Nat.land 0x904201800204840844008824 (rangeMask 35 92)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (peelOutside (151) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_92 = true := by rfl

def hp1Cert_p24_35_95 : List CertTree :=
[(B 0x716562615350 81 (P 0x74726e6a5b585754) (B 0x6a635b54 57 (P 0x6f5f5d5c) (B 0x5f 47 (P 0x52) (B 0 50 (P 0x5855) (B 0 86 (P 0x52) (B 0 72 (X 0x6e605d LeafCert.inExtraK0) (K 0x7b6e5d))))))),(B 0x62534c4b 81 (P 0x7775746f615f5754) (P 0xbbad7f615e5b54))]

theorem checkHp1_p24_35_95 : checkKAll (24) (154) 35 95 (Nat.land 0x904201800204840844008824 (rangeMask 35 95)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (peelOutside (154) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_35_95 = true := by rfl

def hp0Cert_p24_35 : List (List CertTree) := [hp1Cert_p24_35_42,hp1Cert_p24_35_47,hp1Cert_p24_35_50,hp1Cert_p24_35_57,hp1Cert_p24_35_71,hp1Cert_p24_35_72,hp1Cert_p24_35_81,hp1Cert_p24_35_86,hp1Cert_p24_35_92,hp1Cert_p24_35_95]

theorem checkHp0_p24_35 : checkHp0Cert (24) 0x904201800204840844008824 35 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [42,47,50,57,71,72,81,86,92,95] hp0Cert_p24_35 = true := by
  unfold hp0Cert_p24_35
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_35_95 ?_
  rfl

def hp1Cert_p24_42_47 : List CertTree :=
[]

theorem checkHp1_p24_42_47 : checkKAll (24) (113) 42 47 (Nat.land 0x904201800204840844008824 (rangeMask 42 47)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 47)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_47 = true := by rfl

def hp1Cert_p24_42_50 : List CertTree :=
[(K 0x83807f7d7a767372716f6e6d6b696865646157)]

theorem checkHp1_p24_42_50 : checkKAll (24) (116) 42 50 (Nat.land 0x904201800204840844008824 (rangeMask 42 50)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 50)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_50 = true := by rfl

def hp1Cert_p24_42_57 : List CertTree :=
[(P 0x807b)]

theorem checkHp1_p24_42_57 : checkKAll (24) (123) 42 57 (Nat.land 0x904201800204840844008824 (rangeMask 42 57)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (peelOutside (123) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 57)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_57 = true := by rfl

def hp1Cert_p24_42_71 : List CertTree :=
[(B 0x806e5c5b5a59585250 57 D (K 0x827b)),(P 0x746c6b68656461605f56)]

theorem checkHp1_p24_42_71 : checkKAll (24) (137) 42 71 (Nat.land 0x904201800204840844008824 (rangeMask 42 71)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 71)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_71 = true := by rfl

def hp1Cert_p24_42_72 : List CertTree :=
[(B 0x807e7271706f6a6965635f58545251504f4d 57 (P 0x5a) (B 0x5d 50 (K 0x67645c4e) (K 0x67645c4e))),(B 0x8074726e6a676564605f5c58545251504f 57 (P 0x7b6c6b5d) (X 0x6b5d (LeafCert.neither [51,21] [(57,[(-13,1)])] [51,21] [[(51,1),(57,1),(59,1),(65,1),(81,1),(87,1)],[(21,1),(29,1),(57,-1),(59,-1),(65,-1),(81,-1),(95,1),(117,1)]] 0x8200020a08000000000000 1 [(-13,2)]))),(B 0xac9c837e7c716b6a68636059545251504d4b 57 (P 0x56) (B 0 50 (K 0x726c) (X 0x726c644e (LeafCert.neither [57,21] [(51,[(-20,1)])] [57,21] [[(51,1),(57,1),(80,1),(81,1),(86,1),(87,1)],[(21,1),(50,1),(51,1),(87,1),(116,1),(117,1)]] 0xc300000208000000000000 1 [(-20,-2)]))))]

theorem checkHp1_p24_42_72 : checkKAll (24) (138) 42 72 (Nat.land 0x904201800204840844008824 (rangeMask 42 72)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (peelOutside (138) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 72)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_72 = true := by rfl

def hp1Cert_p24_42_81 : List CertTree :=
[(P 0x686361605f5e5c5b5a504d),(P 0x7a706f6e6b69),(P 0x787771706e6b69656463615f5e5b5a5754),(P 0x585754)]

theorem checkHp1_p24_42_81 : checkKAll (24) (147) 42 81 (Nat.land 0x904201800204840844008824 (rangeMask 42 81)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (peelOutside (147) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_81 = true := by rfl

def hp1Cert_p24_42_86 : List CertTree :=
[(P 0x807c7b746e6c),(P 0x63615f5e5c5b5956),(P 0x63615f5e5c5b5956),(P 0x7473726e6d)]

theorem checkHp1_p24_42_86 : checkKAll (24) (152) 42 86 (Nat.land 0x904201800204840844008824 (rangeMask 42 86)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 86)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_86 = true := by rfl

def hp1Cert_p24_42_92 : List CertTree :=
[(B 0x716f656052504d 57 (P 0x76746a695f5c53) (P 0x6e6753)),(B 0x6aa79e8f807c5c5652504d 57 (P 0x6e6b655f5e53) (P 0x7673725e53)),(P 0x767473716b6a65645f5e5c5b),(P 0x6d6b6a67),(P 0x6e6b6a67625e5c),(P 0x777473706f6b6a675e5c5a565350),(B 0x675e5c 71 D (B 0x7d706d65 57 D (B 0 81 (P 0x5b) (B 0 72 (B 0x96786e 50 (X 0x58 LeafCert.inExtraK0) (X 0x58 LeafCert.inExtraK0)) (B 0x746e6a 50 (X 0x58 LeafCert.inExtraK0) (X 0x58 LeafCert.inExtraK0))))))]

theorem checkHp1_p24_42_92 : checkKAll (24) (158) 42 92 (Nat.land 0x904201800204840844008824 (rangeMask 42 92)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (peelOutside (158) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 92)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_92 = true := by rfl

def hp1Cert_p24_42_95 : List CertTree :=
[(B 0xa673716f6a696562605b5753 50 (P 0x58) (B 0 57 (P 0x5f) (B 0 72 (P 0x67) (B 0 81 (P 0x63) (B 0 86 (P 0x59) (K 0)))))),(P 0x8071676562615f58),(B 0x7b73716b6a6562615f5c5b 72 (P 0x6e67) (P 0x6e67)),(P 0x7e7b6b6a6765),(P 0x7472716a69676562615f5e),(P 0x716d6b67),(B 0x84716562534d4c 86 (P 0xa06d6b565250) (B 0x6d67615e564f 72 (P 0x6b6a64) (P 0x7f6e6b)))]

theorem checkHp1_p24_42_95 : checkKAll (24) (161) 42 95 (Nat.land 0x904201800204840844008824 (rangeMask 42 95)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (peelOutside (161) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 95)) (24))))) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) hp1Cert_p24_42_95 = true := by rfl

def hp0Cert_p24_42 : List (List CertTree) := [hp1Cert_p24_42_47,hp1Cert_p24_42_50,hp1Cert_p24_42_57,hp1Cert_p24_42_71,hp1Cert_p24_42_72,hp1Cert_p24_42_81,hp1Cert_p24_42_86,hp1Cert_p24_42_92,hp1Cert_p24_42_95]

theorem checkHp0_p24_42 : checkHp0Cert (24) 0x904201800204840844008824 42 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [47,50,57,71,72,81,86,92,95] hp0Cert_p24_42 = true := by
  unfold hp0Cert_p24_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p24_42_95 ?_
  rfl

def hp0Cert_p24_47 : List (List CertTree) :=
[]

theorem checkHp0_p24_47 : checkHp0Cert (24) 0x904201800204840844008824 47 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [50,57,71,72,81,86,92,95] hp0Cert_p24_47 = true := by rfl

def hp0Cert_p24_50 : List (List CertTree) :=
[]

theorem checkHp0_p24_50 : checkHp0Cert (24) 0x904201800204840844008824 50 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [57,71,72,81,86,92,95] hp0Cert_p24_50 = true := by rfl

def hp0Cert_p24_57 : List (List CertTree) :=
[]

theorem checkHp0_p24_57 : checkHp0Cert (24) 0x904201800204840844008824 57 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [71,72,81,86,92,95] hp0Cert_p24_57 = true := by rfl

def hp0Cert_p24_71 : List (List CertTree) :=
[]

theorem checkHp0_p24_71 : checkHp0Cert (24) 0x904201800204840844008824 71 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [72,81,86,92,95] hp0Cert_p24_71 = true := by rfl

def hp0Cert_p24_72 : List (List CertTree) :=
[]

theorem checkHp0_p24_72 : checkHp0Cert (24) 0x904201800204840844008824 72 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [81,86,92,95] hp0Cert_p24_72 = true := by rfl

def hp0Cert_p24_81 : List (List CertTree) :=
[]

theorem checkHp0_p24_81 : checkHp0Cert (24) 0x904201800204840844008824 81 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [86,92,95] hp0Cert_p24_81 = true := by rfl

def hp0Cert_p24_86 : List (List CertTree) :=
[]

theorem checkHp0_p24_86 : checkHp0Cert (24) 0x904201800204840844008824 86 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [92,95] hp0Cert_p24_86 = true := by rfl

def hp0Cert_p24_92 : List (List CertTree) :=
[]

theorem checkHp0_p24_92 : checkHp0Cert (24) 0x904201800204840844008824 92 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [95] hp0Cert_p24_92 = true := by rfl

def hp0Cert_p24_95 : List (List CertTree) :=
[]

theorem checkHp0_p24_95 : checkHp0Cert (24) 0x904201800204840844008824 95 (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) [] hp0Cert_p24_95 = true := by rfl

def treeCert_p24 : List (List (List CertTree)) := [hp0Cert_p24_2,hp0Cert_p24_5,hp0Cert_p24_11,hp0Cert_p24_15,hp0Cert_p24_26,hp0Cert_p24_30,hp0Cert_p24_35,hp0Cert_p24_42,hp0Cert_p24_47,hp0Cert_p24_50,hp0Cert_p24_57,hp0Cert_p24_71,hp0Cert_p24_72,hp0Cert_p24_81,hp0Cert_p24_86,hp0Cert_p24_92,hp0Cert_p24_95]

theorem checkTree_p24 : checkForSCert (24) (inExtraK0 (24)) (inExtra (24)) (inLoss (24)) treeCert_p24 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(24 : Int))) = 0x904201800204840844008824 := by rfl
  have hA : (Nat.land 0x904201800204840844008824 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x904201800204840844008824 = [2,5,11,15,26,30,35,42,47,50,57,71,72,81,86,92,95] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p24
  refine checkForSCertLoop_cons checkHp0_p24_2 ?_
  refine checkForSCertLoop_cons checkHp0_p24_5 ?_
  refine checkForSCertLoop_cons checkHp0_p24_11 ?_
  refine checkForSCertLoop_cons checkHp0_p24_15 ?_
  refine checkForSCertLoop_cons checkHp0_p24_26 ?_
  refine checkForSCertLoop_cons checkHp0_p24_30 ?_
  refine checkForSCertLoop_cons checkHp0_p24_35 ?_
  refine checkForSCertLoop_cons checkHp0_p24_42 ?_
  refine checkForSCertLoop_cons checkHp0_p24_47 ?_
  refine checkForSCertLoop_cons checkHp0_p24_50 ?_
  refine checkForSCertLoop_cons checkHp0_p24_57 ?_
  refine checkForSCertLoop_cons checkHp0_p24_71 ?_
  refine checkForSCertLoop_cons checkHp0_p24_72 ?_
  refine checkForSCertLoop_cons checkHp0_p24_81 ?_
  refine checkForSCertLoop_cons checkHp0_p24_86 ?_
  refine checkForSCertLoop_cons checkHp0_p24_92 ?_
  refine checkForSCertLoop_cons checkHp0_p24_95 ?_
  rfl

def hp1Cert_p26_0_9 : List CertTree :=
[]

theorem checkHp1_p26_0_9 : checkKAll (26) (35) 0 9 (Nat.land 0x1200041048008001200201 (rangeMask 0 9)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 9)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_9 = true := by rfl

def hp1Cert_p26_0_21 : List CertTree :=
[]

theorem checkHp1_p26_0_21 : checkKAll (26) (47) 0 21 (Nat.land 0x1200041048008001200201 (rangeMask 0 21)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_21 = true := by rfl

def hp1Cert_p26_0_24 : List CertTree :=
[(P 0x7b76),(P 0x827f76737270)]

theorem checkHp1_p26_0_24 : checkKAll (26) (50) 0 24 (Nat.land 0x1200041048008001200201 (rangeMask 0 24)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 24)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_24 = true := by rfl

def hp1Cert_p26_0_39 : List CertTree :=
[(P 0x7572),(P 0x76757370),(P 0x78767370)]

theorem checkHp1_p26_0_39 : checkKAll (26) (65) 0 39 (Nat.land 0x1200041048008001200201 (rangeMask 0 39)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 39)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_39 = true := by rfl

def hp1Cert_p26_0_51 : List CertTree :=
[(P 0x857e7b76736d6764615b5a58),(P 0x6f6d67),(P 0x736d6c69676664),(P 0x8281787673706764615d5b5a58)]

theorem checkHp1_p26_0_51 : checkKAll (26) (77) 0 51 (Nat.land 0x1200041048008001200201 (rangeMask 0 51)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_51 = true := by rfl

def hp1Cert_p26_0_54 : List CertTree :=
[(P 0x756fa3736c6a6463),(P 0x706a67),(B 0x67646361 21 (P 0x727066) (P 0x9d94858466)),(P 0x726c676657)]

theorem checkHp1_p26_0_54 : checkKAll (26) (80) 0 54 (Nat.land 0x1200041048008001200201 (rangeMask 0 54)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 54)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_54 = true := by rfl

def hp1Cert_p26_0_60 : List CertTree :=
[(B 0x6d6463615d5b585452514e4c 39 (P 0x706760) (B 0x857c7060 24 (P 0x665a) (B 0x5a 21 D (K 0)))),(P 0x70676461),(P 0x766c6a5d),(P 0x70676461),(P 0x857f7c767067a86d6c615d5b585452514e4c),(B 0x7358524e4c49 21 (B 0x968b827c706764615b 9 D (P 0x5a)) (B 0xa6a082 39 (P 0x78767067615b) (B 0x6760 24 (B 0x72706f6a 9 (P 0x6961) (B 0x61 51 D (X 0 LeafCert.inExtraK0))) (P 0x7f78767572706f))))]

theorem checkHp1_p26_0_60 : checkKAll (26) (86) 0 60 (Nat.land 0x1200041048008001200201 (rangeMask 0 60)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 60)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_60 = true := by rfl

def hp1Cert_p26_0_66 : List CertTree :=
[(B 0xb2af7b6a5e55524c4946 21 (P 0x69676158) (B 0x7c6d 54 (P 0x726360585148) (B 0x75615848 24 (P 0x66) (B 0x76 39 (P 0x57) (B 0x63 51 (P 0x5b4b) (K 0x4b)))))),(P 0x73706f6d6361605e58),(P 0x7c706d6c6664605e5855),(P 0x726967646361605d5a58),(P 0x7e7673706d6764615e5b5855524c),(B 0x826a5e5a5855524e4c49 21 D (B 0x6160 24 (P 0x7064) (P 0x54))),(B 0x5e524c494643 39 (B 0xaf827673706d6a6764615855 54 (P 0x48) (P 0x78)) (B 0x5d 21 (P 0x69605ab58276706d6a67615855) (B 0x67 54 (B 0x6f66c482584e 24 (P 0xb2ac706c6a) (P 0x72706c6a)) (B 0x706c616058574e48 24 (P 0xa876756a66) (B 0x786a5a 51 (P 0x6f64) (B 0x7f 9 (K 0x5545) (K 0x5545)))))))]

theorem checkHp1_p26_0_66 : checkKAll (26) (92) 0 66 (Nat.land 0x1200041048008001200201 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_66 = true := by rfl

def hp1Cert_p26_0_81 : List CertTree :=
[(B 0x7b4f49433d3c373634 24 (P 0x756f6c6963605d5a5754514b4842) (B 0x4b 66 (B 0x6ac65e554c39 21 (P 0x6c67615b5852) (P 0x6f6963b8b5b2aca06d)) (B 0xc6a26c5e574c39 54 (B 0x7361605845 39 (P 0x7e675a54) (P 0x7c765a54)) (P 0x72a39c757361605845)))),(P 0x82736f6a605b5854524f4c49),(P 0x6c6a635e585755544f4c),(P 0x6764615e5d585754),(P 0x736a615e5b58574f4c4b49),(B 0x736a58574f4e4c4b4946 21 (B 0x7c767567665b52 39 (P 0x51) (P 0x6f)) (P 0xac7c76615a52)),(P 0xab968582736f6a605b585754524f4c49),(B 0x4f4c4946433d3c 51 (P 0x827364615e5b) (B 0x57 21 (P 0x827f67615e5b585552) (B 0 60 (P 0x605d5b3f) (B 0x5b5248 39 (P 0x7069675d5451) (P 0x7f736f675d)))))]

theorem checkHp1_p26_0_81 : checkKAll (26) (107) 0 81 (Nat.land 0x1200041048008001200201 (rangeMask 0 81)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_81 = true := by rfl

def hp1Cert_p26_0_84 : List CertTree :=
[(B 0x67524946433d3a373634 21 (B 0x615e5855c06c665d5748423f 24 D (B 0 51 D (B 0 54 (B 0 60 (P 0x5a) (P 0x78)) (P 0x60)))) (B 0x58 54 (P 0x605e5755514c48) (B 0x61 39 (P 0x6f6d6ab5af605e514c) (B 0 66 (B 0x5e5755 24 (B 0x7045 51 (B 0x7c6d6c64635d 60 (P 0x5b42) (X 0x42 LeafCert.inExtraK0)) (P 0x857f7c76756d64635d)) (B 0xc79c72 51 (P 0x977c7664635d) (B 0xb87c76756d6c645d 60 (P 0x42) (X 0 LeafCert.inExtraK0)))) (B 0xc0705e5755453c 60 (B 0x8578736c 24 (P 0x7c6f42) (P 0x665b5a)) (P 0x857f76736d6c)))))),(B 0x7c675e5d57524c49 54 (P 0x605851) (B 0xb49f968261 39 (P 0x5a) (P 0x72))),(B 0x675e5b58524c49464543 51 (B 0x7fa87c6d635d54 39 (P 0x57) (P 0x5a)) (P 0x968e8d847064635d544b)),(P 0x61605e5d585754),(P 0x6463b1766d67615e5d5854524c),(P 0x9c9a9485766d6a67615e58524c49),(B 0x6c675e5b58524c49464543 39 (P 0xab7f706d6a5a57) (B 0x9d7f6da873705a57 54 (B 0x48 51 D (X 0 LeafCert.inExtraK0)) (P 0x6648))),(B 0x675e5b5855524c494645433d 54 (P 0xa89c9a998d826a) (B 0x706a 39 (P 0x736d6c6461) (P 0x6c6461c473))),(B 0x605d575452514b49483937 21 (P 0x58) (B 0 24 (P 0x726f6c635a) (B 0 9 (B 0xc05a4f 60 (P 0x826c5b) (P 0x6d6c5b)) (P 0x72635e5a4f4c))))]

theorem checkHp1_p26_0_84 : checkKAll (26) (110) 0 84 (Nat.land 0x1200041048008001200201 (rangeMask 0 84)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 84)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_0_84 = true := by rfl

def hp0Cert_p26_0 : List (List CertTree) := [hp1Cert_p26_0_9,hp1Cert_p26_0_21,hp1Cert_p26_0_24,hp1Cert_p26_0_39,hp1Cert_p26_0_51,hp1Cert_p26_0_54,hp1Cert_p26_0_60,hp1Cert_p26_0_66,hp1Cert_p26_0_81,hp1Cert_p26_0_84]

theorem checkHp0_p26_0 : checkHp0Cert (26) 0x1200041048008001200201 0 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [9,21,24,39,51,54,60,66,81,84] hp0Cert_p26_0 = true := by
  unfold hp0Cert_p26_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_0_84 ?_
  rfl

def hp1Cert_p26_9_21 : List CertTree :=
[]

theorem checkHp1_p26_9_21 : checkKAll (26) (56) 9 21 (Nat.land 0x1200041048008001200201 (rangeMask 9 21)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 21)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_21 = true := by rfl

def hp1Cert_p26_9_24 : List CertTree :=
[(P 0x8e8b84827f7c7b78706f6c69)]

theorem checkHp1_p26_9_24 : checkKAll (26) (59) 9 24 (Nat.land 0x1200041048008001200201 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_24 = true := by rfl

def hp1Cert_p26_9_39 : List CertTree :=
[(P 0x8b84827c706c6a696661)]

theorem checkHp1_p26_9_39 : checkKAll (26) (74) 9 39 (Nat.land 0x1200041048008001200201 (rangeMask 9 39)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 39)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_39 = true := by rfl

def hp1Cert_p26_9_51 : List CertTree :=
[(B 0x9d84827f7c706d6a6461605b 24 (X 0x5a LeafCert.inExtraK0) (P 0x695a)),(B 0x9d7f7e7c7b75706d6a64615b 21 (P 0x69) (P 0x6966)),(P 0x8b847f7c78706f6d6c6a6461605b)]

theorem checkHp1_p26_9_51 : checkKAll (26) (86) 9 51 (Nat.land 0x1200041048008001200201 (rangeMask 9 51)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 51)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_51 = true := by rfl

def hp1Cert_p26_9_54 : List CertTree :=
[(P 0x75706d6a6966615d5b5a5552),(X 0xa97c72706f6d6a6961605d5b5a5855 LeafCert.inExtraK0),(X 0xa97c72706f6d6a6961605d5a5855 LeafCert.inExtraK0),(B 0x94857f706d6a64615d5b5855524e4b 21 D (P 0x6f6051))]

theorem checkHp1_p26_9_54 : checkKAll (26) (89) 9 54 (Nat.land 0x1200041048008001200201 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_54 = true := by rfl

def hp1Cert_p26_9_60 : List CertTree :=
[(P 0x7372706a67666463615d5b),(B 0x9c766c6a666463615d5b 39 (P 0x60) (P 0x6f69)),(B 0x8573645d55 21 (P 0x6766615b57) (P 0x76756d6c57)),(B 0x6f6c6963 21 (P 0x67) (P 0x787675))]

theorem checkHp1_p26_9_60 : checkKAll (26) (95) 9 60 (Nat.land 0x1200041048008001200201 (rangeMask 9 60)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 60)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_60 = true := by rfl

def hp1Cert_p26_9_66 : List CertTree :=
[(B 0x82766d6a615e5b5552514f4c 39 (P 0xb8ac847c706f6c69) (P 0xa68469)),(B 0x767569b5a6706dab7b645e5b55524f4c 39 (P 0x7f7e63) (P 0x7e63)),(P 0x5a),(B 0xa6756daba2858270645e5b55524c 39 (B 0x7e635a 21 (X 0 LeafCert.inExtraK0) (P 0x60)) (B 0xb87f7e 21 (P 0x60) (P 0x6357))),(P 0xa39c827c78766f6d6a61605e5d5b5552514f4c),(B 0x55524f4c45 21 (P 0xb5af9182736d6a675e5b) (B 0x6d5e 54 (B 0x827c76615b57514e48 39 D (P 0x84)) (B 0x6c57514e48 39 (P 0x6a6760) (B 0x84 51 (P 0x947c7569) (B 0xb1a9a39c9a968581 24 (P 0x6454) (K 0x54))))))]

theorem checkHp1_p26_9_66 : checkKAll (26) (101) 9 66 (Nat.land 0x1200041048008001200201 (rangeMask 9 66)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 66)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_66 = true := by rfl

def hp1Cert_p26_9_81 : List CertTree :=
[(B 0x676663605a54 60 (P 0x64) (B 0x6f5b 54 (P 0x726d69) (P 0x8b8276))),(B 0xb5a67b5e554f4c4645 54 (P 0x827c6f6a60) (B 0 60 (B 0x5a52 51 (P 0x847c) (B 0x76 39 (P 0x6a69675b) (X 0xa9a3856a LeafCert.inExtraK0))) (B 0x7869615a52 39 (B 0x73 51 (P 0x7f7063) (P 0x6f63)) (B 0x6a 51 (X 0x81726f63 LeafCert.inExtraK0) (P 0x72706463))))),(P 0x6764615e),(P 0x6764615e),(P 0x736f),(B 0x9f736455524f 24 (P 0xab635a57544c) (B 0x61544c 54 (P 0x605b584e) (B 0x947f766a 51 (B 0x7c69 39 (P 0x5d) (P 0x51)) (B 0x66 39 (P 0x675b) (P 0x7270695b))))),(B 0x5e554f4c4645 54 (P 0x827c756a60574e) (B 0x61 60 (B 0x826d645a5248 39 (P 0xa9a3a29484) (B 0xa36a 51 (P 0x635b54) (P 0x817f72635b))) (B 0x827869665a575248 39 (B 0x73 51 (P 0x7f7063) (P 0x6f63)) (B 0x6a 51 (P 0x6f6463) (P 0x72706f63)))))]

theorem checkHp1_p26_9_81 : checkKAll (26) (116) 9 81 (Nat.land 0x1200041048008001200201 (rangeMask 9 81)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 81)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_81 = true := by rfl

def hp1Cert_p26_9_84 : List CertTree :=
[(B 0x8267615855524f4c4643403d3c 60 (P 0x8e7f7c7876706ab1ae9f73644e4b3f) (B 0x5a4b423f 66 (B 0x69605e5739 39 D (P 0x7e)) (P 0x7e706d6a695e))),(B 0x7b67615855524f4c464342403d3c3a 60 (P 0xae9f8576736a644b3f) (B 0x4b 66 (P 0x706c5e5739) (B 0x7f705e 51 (P 0x76756f48) (B 0x84756d66 39 (B 0 54 (P 0x725445) (X 0x726354 LeafCert.inExtraK0)) (B 0 54 (X 0x7c7254 (LeafCert.neitherK0 [(2,[(-52,1),(-22,-1)])])) (P 0x72635445)))))),(P 0x7c72706d6361605e5b5a585755524f4c4b46),(P 0x5d5b5a5755),(P 0x7c72706d6361605e5b5a585755524f4c4b46),(P 0x7673706d6c6764615e5b5a585755524f4c4b434240),(B 0x70615e5b585755524f4c46 60 (P 0x76736c6a644b) (P 0x6c694b)),(B 0x615a5755545251392d 21 (P 0x6967666058) (P 0x7269676058))]

theorem checkHp1_p26_9_84 : checkKAll (26) (119) 9 84 (Nat.land 0x1200041048008001200201 (rangeMask 9 84)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 84)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_9_84 = true := by rfl

def hp0Cert_p26_9 : List (List CertTree) := [hp1Cert_p26_9_21,hp1Cert_p26_9_24,hp1Cert_p26_9_39,hp1Cert_p26_9_51,hp1Cert_p26_9_54,hp1Cert_p26_9_60,hp1Cert_p26_9_66,hp1Cert_p26_9_81,hp1Cert_p26_9_84]

theorem checkHp0_p26_9 : checkHp0Cert (26) 0x1200041048008001200201 9 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [21,24,39,51,54,60,66,81,84] hp0Cert_p26_9 = true := by
  unfold hp0Cert_p26_9
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_9_84 ?_
  rfl

def hp1Cert_p26_21_24 : List CertTree :=
[]

theorem checkHp1_p26_21_24 : checkKAll (26) (71) 21 24 (Nat.land 0x1200041048008001200201 (rangeMask 21 24)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 24)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_24 = true := by rfl

def hp1Cert_p26_21_39 : List CertTree :=
[(K 0x978885817e7c78706d6c66)]

theorem checkHp1_p26_21_39 : checkKAll (26) (86) 21 39 (Nat.land 0x1200041048008001200201 (rangeMask 21 39)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 39)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_39 = true := by rfl

def hp1Cert_p26_21_51 : List CertTree :=
[(B 0xa0857f7c7b706d6764615e5852514c 39 (X 0x9a8e8b8478605a54 LeafCert.inExtraK0) (P 0x7e6f6963605a5754))]

theorem checkHp1_p26_21_51 : checkKAll (26) (98) 21 51 (Nat.land 0x1200041048008001200201 (rangeMask 21 51)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 51)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_51 = true := by rfl

def hp1Cert_p26_21_54 : List CertTree :=
[(P 0x817f7c76756d6a69676664615e5d5b57),(B 0x7c76706d615e5d5b 24 (P 0xa3817e7875726f) D)]

theorem checkHp1_p26_21_54 : checkKAll (26) (101) 21 54 (Nat.land 0x1200041048008001200201 (rangeMask 21 54)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 54)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_54 = true := by rfl

def hp1Cert_p26_21_60 : List CertTree :=
[(B 0xbea07b675e5b584c49 54 (P 0x858278756f6a6966636045) (B 0x7661 51 (P 0x7f7c736d6664605d4b48) (B 0x817c6664605d5a4b48 39 (P 0x5751) (P 0x7f72706d635751)))),(P 0x9a8178767573706d6c696661605e5d5b54),(B 0x97857f7e7c76736d6764615e5b58574e4c4b49 39 (P 0x725d5a54) (K 0x786f5d5a51)),(P 0x7f769f9d9c90826a676663615e54)]

theorem checkHp1_p26_21_60 : checkKAll (26) (107) 21 60 (Nat.land 0x1200041048008001200201 (rangeMask 21 60)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 60)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_60 = true := by rfl

def hp1Cert_p26_21_66 : List CertTree :=
[(B 0x7b67615e5b5855 60 (B 0x75726f635d 39 D (P 0x7e73)) (P 0x85706d6a6460)),(P 0x847f7c7673706d6a6764615e5b5a58)]

theorem checkHp1_p26_21_66 : checkKAll (26) (113) 21 66 (Nat.land 0x1200041048008001200201 (rangeMask 21 66)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 66)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_66 = true := by rfl

def hp1Cert_p26_21_81 : List CertTree :=
[(B 0xbbb8aba07b67645b58524f4c49463f3a39 60 (P 0x706f6663605d) (P 0x9781706f60)),(B 0x6d6a615e5b58524c4b4946 54 (P 0x6963604e) (P 0xaf726054)),(B 0x7673706a676361605e5d5b5a584f4c4b49 51 (P 0x6651) (B 0x51 54 (P 0x4e) (K 0x54))),(B 0x6d6a67615e5b58524f4b4946 60 (B 0x857657 39 (P 0x6c5a45) (P 0x73705a45)) D)]

theorem checkHp1_p26_21_81 : checkKAll (26) (128) 21 81 (Nat.land 0x1200041048008001200201 (rangeMask 21 81)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 81)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_81 = true := by rfl

def hp1Cert_p26_21_84 : List CertTree :=
[(B 0xae7b67646158524f4c4943423f3d 60 (P 0x706f6963604e4b) (B 0x4b 51 (P 0x9784817f7c76706d6a5b) (B 0 54 (P 0x75706f6d6a665b54) (B 0x978578a3766f5451 66 (P 0x48) (B 0x70 39 (K 0x6045) (K 0x6045)))))),(B 0xb16c6a6758524c49 24 (P 0xac9f84c475615e) (B 0x9f7f7670615e48 60 (P 0x4b) (B 0x69605a 51 D (B 0x7e 54 D (K 0x51))))),(B 0x6daea3a294856c675d5b585752 24 (B 0x7c6f 39 (P 0x63) (P 0x72)) (P 0x54)),(B 0x6daea3a294856c675d5b585752 24 (B 0x7c6f 39 (P 0x63) (P 0x72)) (P 0x54)),(B 0x6758 24 (P 0x9f736461) (B 0xae9f7364615b 39 (P 0x8470) (B 0x70 51 (B 0 54 (P 0x6660) (P 0x5d)) (B 0 54 (P 0x5d) (P 0x6660))))),(B 0xb16c6a6758524c49 24 (P 0xb575615e) (P 0xb59f7f7670615e48)),(P 0xaeaca9a3a09d977b676158524f4c4b49454339)]

theorem checkHp1_p26_21_84 : checkKAll (26) (131) 21 84 (Nat.land 0x1200041048008001200201 (rangeMask 21 84)) (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 21) (Nat.shiftLeft 1 84)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_21_84 = true := by rfl

def hp0Cert_p26_21 : List (List CertTree) := [hp1Cert_p26_21_24,hp1Cert_p26_21_39,hp1Cert_p26_21_51,hp1Cert_p26_21_54,hp1Cert_p26_21_60,hp1Cert_p26_21_66,hp1Cert_p26_21_81,hp1Cert_p26_21_84]

theorem checkHp0_p26_21 : checkHp0Cert (26) 0x1200041048008001200201 21 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [24,39,51,54,60,66,81,84] hp0Cert_p26_21 = true := by
  unfold hp0Cert_p26_21
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_21_84 ?_
  rfl

def hp1Cert_p26_24_39 : List CertTree :=
[]

theorem checkHp1_p26_24_39 : checkKAll (26) (89) 24 39 (Nat.land 0x1200041048008001200201 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_24_39 = true := by rfl

def hp1Cert_p26_24_51 : List CertTree :=
[(K 0x9784817f7e7c7873706f6c67666461605b5a)]

theorem checkHp1_p26_24_51 : checkKAll (26) (101) 24 51 (Nat.land 0x1200041048008001200201 (rangeMask 24 51)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_24_51 = true := by rfl

def hp1Cert_p26_24_54 : List CertTree :=
[(P 0x85827e6f6d6a6966)]

theorem checkHp1_p26_24_54 : checkKAll (26) (104) 24 54 (Nat.land 0x1200041048008001200201 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_24_54 = true := by rfl

def hp1Cert_p26_24_60 : List CertTree :=
[(P 0x757372706f6c6a646361605e5d5b),(B 0xa38475aca9a8a0857c7b766d66615d5b54524f4e4c 39 (P 0x6a51) (K 0x706f5a)),(B 0xa0827c7b76706a64615e5b524f4e4c 51 (P 0x6663) (B 0x66544b 39 (P 0x5751) (P 0x7e6f6963605d5a51)))]

theorem checkHp1_p26_24_60 : checkKAll (26) (110) 24 60 (Nat.land 0x1200041048008001200201 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_24_60 = true := by rfl

def hp1Cert_p26_24_66 : List CertTree :=
[(P 0x736f6d6a69676664615e5d5b5a575554),(K 0x817f7e6f6d6a69676664615e5d5b5a575554),(P 0x9984827e78766f6663),(B 0xa07b64615e5b55524c4b 54 (B 0xa29c7c76 51 (P 0x85817f78756657) (B 0x726fb8b2ac7f6657 39 (P 0x51) (K 0))) (P 0x849c998278766a604e))]

theorem checkHp1_p26_24_66 : checkKAll (26) (116) 24 66 (Nat.land 0x1200041048008001200201 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_24_66 = true := by rfl

def hp1Cert_p26_24_81 : List CertTree :=
[(B 0x6d645e554f4c4846 60 (B 0xc16a615b5a5752 51 (P 0x7c78767569) (B 0x7569 54 D (P 0x787672))) (B 0x85786c69615a574b 54 (B 0 51 (P 0x7f726f54) (P 0x6f51)) (B 0x6a60 51 (P 0x6f) (P 0x7e72)))),(B 0x5bc0646157524f 39 (P 0x75736c5e) (B 0x787673706c635e5a 51 (P 0x6a) (P 0x9d8e857f))),(B 0x6d645e554f4c4846 60 (B 0x6a615b5752 54 (P 0x9c8e8d85847c7876) (B 0x69c184 51 D (X 0x7672 LeafCert.inExtraK0))) (B 0x85786c69615a574b 54 (B 0 51 (P 0xb88e817f726f) (P 0x6f51)) (B 0x6a60 51 (P 0x6f) (P 0x7e72))))]

theorem checkHp1_p26_24_81 : checkKAll (26) (131) 24 81 (Nat.land 0x1200041048008001200201 (rangeMask 24 81)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_24_81 = true := by rfl

def hp1Cert_p26_24_84 : List CertTree :=
[(B 0x6d6a6764615e5b58554f4c4b 51 (P 0x9784817f7c7670) (B 0x7551 66 (P 0x7f7048) (B 0xa37f70 60 (P 0x6c4e) (B 0 54 (K 0x817254) (K 0x817254))))),(P 0x695755),(B 0x7673706c696664615e5b 54 (P 0x6a60) (P 0x6a60)),(B 0x615b58554c4b 51 (P 0x6a676663605d5751) (B 0x6d6351 60 (B 0x645a4e 54 (P 0x7c7876706a60) (P 0x7672706a60)) (B 0xaeac76706c645a 54 (P 0x786a54) (K 0x6a6654)))),(P 0x817875726f6c696663bbb8b5ac7b6158554f4c4b48)]

theorem checkHp1_p26_24_84 : checkKAll (26) (134) 24 84 (Nat.land 0x1200041048008001200201 (rangeMask 24 84)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 84)) (26))))) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) hp1Cert_p26_24_84 = true := by rfl

def hp0Cert_p26_24 : List (List CertTree) := [hp1Cert_p26_24_39,hp1Cert_p26_24_51,hp1Cert_p26_24_54,hp1Cert_p26_24_60,hp1Cert_p26_24_66,hp1Cert_p26_24_81,hp1Cert_p26_24_84]

theorem checkHp0_p26_24 : checkHp0Cert (26) 0x1200041048008001200201 24 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [39,51,54,60,66,81,84] hp0Cert_p26_24 = true := by
  unfold hp0Cert_p26_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_24_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_24_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p26_24_84 ?_
  rfl

def hp0Cert_p26_39 : List (List CertTree) :=
[[(P 0x75736664),(B 0x857673706d6c61 51 (X 0x847f63 LeafCert.inExtraK0) (P 0x7c7875726663))],[(B 0x85736d6c6a5b5a 54 (B 0x847f7670 51 (P 0x5d) (P 0x78726f6960)) (B 0x848263 51 (P 0x6660) (P 0x7876725d)))],[(B 0x7c76706f5d5b5752 60 (P 0x7873) D),(P 0x766f6d605e5b5755),(P 0x766f6d605e5b5755)],[(B 0x7b67 54 (P 0x817f7c7673706d6a5e5b5452) (B 0x54 60 (P 0x7573726f6c6a69665e5d5b5a58) (P 0x7875726f6c6a6966645d5a))),(B 0x67645e5b58 66 (P 0x9a817e7c767573706d57) (B 0xa3999690817f7270636057 60 (P 0x5a) (K 0))),(P 0x84827673706f6d6c6a69676663605e5d5a),(B 0x9f9a817f7c76756c6a6463605e5b58 60 (P 0x5a) (K 0)),(B 0x7b5a5754514b48 51 (P 0x7875726f6c676361605d5b4f) (B 0x85817872aca9756f6c6764 60 (B 0x735b58 54 (P 0x52) (P 0x6d)) (P 0x735b58)))]]

theorem checkHp0_p26_39 : checkHp0Cert (26) 0x1200041048008001200201 39 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [51,54,60,66,81,84] hp0Cert_p26_39 = true := by rfl

def hp0Cert_p26_51 : List (List CertTree) :=
[[(P 0x63)],[(B 0x9a97948e858482817f7c7370675e5b5855 60 (P 0x605d5a57) D),(P 0x605e5d5b5a58)],[(P 0x7c735554),(P 0x6463615d5a)],[(B 0x827c7b6d6a675e5d5b57 60 (P 0x705a) (P 0x7e75726f69)),(P 0x7c7670),(B 0x9485817c76706d6c6a6766 54 (P 0x72) (P 0x63)),(B 0x7c7b6d6a675e5d5b57 60 (P 0x9a94857f76706f6c) (P 0x8175726c5a))]]

theorem checkHp0_p26_51 : checkHp0Cert (26) 0x1200041048008001200201 51 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [54,60,66,81,84] hp0Cert_p26_51 = true := by rfl

def hp0Cert_p26_54 : List (List CertTree) :=
[[],[],[(B 0x827c6d66615b 66 (P 0x676360) (P 0x7f787675726a63))],[(B 0x827c76736f6d6a6967 66 (P 0x726c) (P 0x786c)),(P 0x827e7c787673706f6d6c6a6966),(P 0x978584829a7f7c7b73706d6a67635e58)]]

theorem checkHp0_p26_54 : checkHp0Cert (26) 0x1200041048008001200201 54 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [60,66,81,84] hp0Cert_p26_54 = true := by rfl

def hp0Cert_p26_60 : List (List CertTree) :=
[[],[(P 0x827e78766a69676663)],[(P 0x7f7c78767572706f6d6a66646160),(P 0x99968b8584827c78726f6c69676660)]]

theorem checkHp0_p26_60 : checkHp0Cert (26) 0x1200041048008001200201 60 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [66,81,84] hp0Cert_p26_60 = true := by rfl

def hp0Cert_p26_66 : List (List CertTree) :=
[[(P 0x7e7c7b787673726f6d6c6663)]]

theorem checkHp0_p26_66 : checkHp0Cert (26) 0x1200041048008001200201 66 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [81,84] hp0Cert_p26_66 = true := by rfl

def hp0Cert_p26_81 : List (List CertTree) :=
[[]]

theorem checkHp0_p26_81 : checkHp0Cert (26) 0x1200041048008001200201 81 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [84] hp0Cert_p26_81 = true := by rfl

def hp0Cert_p26_84 : List (List CertTree) :=
[]

theorem checkHp0_p26_84 : checkHp0Cert (26) 0x1200041048008001200201 84 (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) [] hp0Cert_p26_84 = true := by rfl

def treeCert_p26 : List (List (List CertTree)) := [hp0Cert_p26_0,hp0Cert_p26_9,hp0Cert_p26_21,hp0Cert_p26_24,hp0Cert_p26_39,hp0Cert_p26_51,hp0Cert_p26_54,hp0Cert_p26_60,hp0Cert_p26_66,hp0Cert_p26_81,hp0Cert_p26_84]

theorem checkTree_p26 : checkForSCert (26) (inExtraK0 (26)) (inExtra (26)) (inLoss (26)) treeCert_p26 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(26 : Int))) = 0x1200041048008001200201 := by rfl
  have hA : (Nat.land 0x1200041048008001200201 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1200041048008001200201 = [0,9,21,24,39,51,54,60,66,81,84] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p26
  refine checkForSCertLoop_cons checkHp0_p26_0 ?_
  refine checkForSCertLoop_cons checkHp0_p26_9 ?_
  refine checkForSCertLoop_cons checkHp0_p26_21 ?_
  refine checkForSCertLoop_cons checkHp0_p26_24 ?_
  refine checkForSCertLoop_cons checkHp0_p26_39 ?_
  refine checkForSCertLoop_cons checkHp0_p26_51 ?_
  refine checkForSCertLoop_cons checkHp0_p26_54 ?_
  refine checkForSCertLoop_cons checkHp0_p26_60 ?_
  refine checkForSCertLoop_cons checkHp0_p26_66 ?_
  refine checkForSCertLoop_cons checkHp0_p26_81 ?_
  refine checkForSCertLoop_cons checkHp0_p26_84 ?_
  rfl

end Gk04
