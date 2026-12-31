import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p27_2_24 : List CertTree :=
[(P 0x82817b7873),(P 0x7e7d7b78)]

theorem checkHp1_p27_2_24 : checkKAll (27) (53) 2 24 (Nat.land 0x100100021844908141020024 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_24 = true := by rfl

def hp1Cert_p27_2_30 : List CertTree :=
[(P 0x72706c6a6967)]

theorem checkHp1_p27_2_30 : checkKAll (27) (59) 2 30 (Nat.land 0x100100021844908141020024 (rangeMask 2 30)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_30 = true := by rfl

def hp1Cert_p27_2_32 : List CertTree :=
[(P 0x7d7b777372)]

theorem checkHp1_p27_2_32 : checkKAll (27) (61) 2 32 (Nat.land 0x100100021844908141020024 (rangeMask 2 32)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_32 = true := by rfl

def hp1Cert_p27_2_39 : List CertTree :=
[(B 0x706d6a6764 24 (P 0x7f7b7263) D),(P 0x757372706f),(P 0x757370),(B 0xa681706e6a 24 (P 0x7a) D)]

theorem checkHp1_p27_2_39 : checkKAll (27) (68) 2 39 (Nat.land 0x100100021844908141020024 (rangeMask 2 39)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_39 = true := by rfl

def hp1Cert_p27_2_44 : List CertTree :=
[(P 0x8274706b6a67666462),(P 0x7170),(P 0x80706d6c6b646362)]

theorem checkHp1_p27_2_44 : checkKAll (27) (73) 2 44 (Nat.land 0x100100021844908141020024 (rangeMask 2 44)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 44)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_44 = true := by rfl

def hp1Cert_p27_2_47 : List CertTree :=
[(P 0x91837f7d6d6a6867635f5e5b),(P 0x7c736f6d6a68),(B 0x9c867d7b7775 17 (P 0x7c6f6d64) (P 0x7c6f6d64)),(P 0x7c736f6d6a68),(B 0x7d685f 5 (P 0x826d646360) (P 0x837c726d6a6360)),(P 0x8886837f746d6a68635f5e)]

theorem checkHp1_p27_2_47 : checkKAll (27) (76) 2 47 (Nat.land 0x100100021844908141020024 (rangeMask 2 47)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 47)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_47 = true := by rfl

def hp1Cert_p27_2_50 : List CertTree :=
[(B 0x827d736e6d676665615d5c 24 (P 0x6b) D),(P 0x827673726f6e676564615d5c),(P 0x686761),(P 0x736e6a),(B 0x7a756561 5 (P 0x66) (P 0x63)),(B 0xa086706e65615c54 24 (P 0x6b62) D),(B 0x7d6e65615d5c 24 (P 0x6b) D)]

theorem checkHp1_p27_2_50 : checkKAll (27) (79) 2 50 (Nat.land 0x100100021844908141020024 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_50 = true := by rfl

def hp1Cert_p27_2_54 : List CertTree :=
[(B 0x72635e5754 30 (P 0x6966) (B 0x84756a66 44 (P 0x5b) (B 0x7f7c78 24 (P 0x7d6f6b) D))),(B 0x726f676361 24 (P 0x9184827a) D),(P 0x7a726f67),(P 0x8f867b706f67),(B 0x726f676361 24 (P 0x9184827a) D),(P 0x726d6a62615e5b),(B 0x97837d6f615f5b 24 (B 0x91847a716b 17 D (B 0 39 D (P 0x63))) D),(P 0x7a6f6e65635c)]

theorem checkHp1_p27_2_54 : checkKAll (27) (83) 2 54 (Nat.land 0x100100021844908141020024 (rangeMask 2 54)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_54 = true := by rfl

def hp1Cert_p27_2_59 : List CertTree :=
[(B 0x775c5753 24 (P 0x625f) D),(P 0x7c776f67646361605e5c5b),(P 0x6f67),(B 0x7e716e6764636160 24 D D),(P 0x6d67646361605e5c5b),(P 0x827c7776706f6361605e5c5b),(B 0x736e615d5c 24 (P 0x6562) D),(B 0x776f5c5453514f 24 (P 0x837d66655f) D)]

theorem checkHp1_p27_2_59 : checkKAll (27) (88) 2 59 (Nat.land 0x100100021844908141020024 (rangeMask 2 59)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (peelOutside (88) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 59)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_59 = true := by rfl

def hp1Cert_p27_2_60 : List CertTree :=
[(B 0x6c696764 44 (P 0x83) (P 0x70)),(P 0x6f6967),(P 0x8075706f6967),(B 0x7d696860 44 (P 0x5e5d) (P 0x78766f6d)),(B 0x69 17 (P 0x806f) (P 0x6c)),(B 0x756f6961605755 30 (P 0x827770) (P 0x7f70)),(P 0x8677695c5553)]

theorem checkHp1_p27_2_60 : checkKAll (27) (89) 2 60 (Nat.land 0x100100021844908141020024 (rangeMask 2 60)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 60)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_60 = true := by rfl

def hp1Cert_p27_2_65 : List CertTree :=
[(B 0x56524d 60 (P 0x514e4b) (B 0x574e 24 (P 0x62605f5c) D)),(P 0x6f6460),(P 0x73706e6a635f5e5d),(B 0x5d 24 (P 0x6f6d64605f5c) D),(P 0x7a756f6b66645d56),(B 0x64615d56524f4e4d 24 (B 0x7a605f5c 30 (P 0x65) (P 0x8270)) D),(B 0x69605652 59 (P 0x86776f614f) (B 0x6b4f 24 (P 0x9e847a645f) (B 0x7a71645f 39 (P 0x756e) (P 0x806e))))]

theorem checkHp1_p27_2_65 : checkKAll (27) (94) 2 65 (Nat.land 0x100100021844908141020024 (rangeMask 2 65)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_65 = true := by rfl

def hp1Cert_p27_2_80 : List CertTree :=
[(B 0x575250474543403f3e3d 54 (P 0x6f5e5d5c5b5451) (B 0x665d51 24 (P 0x6b5f5e5b4d) (B 0x5f 60 (P 0x695e5b4b) D))),(B 0x736260b2645c 32 D (P 0x85)),(B 0x6b62605d55 54 (B 0x7d7554 50 (B 0 32 (B 0 17 D (B 0 30 (P 0x56) (B 0 39 D (B 0 44 D (B 0 47 (P 0x5b) (K 0)))))) (P 0x58)) (P 0x84)) (P 0x6f54)),(B 0x5d4f4e 24 (B 0x616055504d 54 (B 0x7d756f54 30 (P 0x56) (P 0x70)) (P 0x6f54)) D),(B 0x69605c55 59 (P 0x866f62614f) (B 0x6b4f 24 (P 0x9e847a6250) (P 0x746250))),(B 0x6260b2645c 44 (P 0x7f73) (B 0x73 32 D (P 0x85)))]

theorem checkHp1_p27_2_80 : checkKAll (27) (109) 2 80 (Nat.land 0x100100021844908141020024 (rangeMask 2 80)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 80)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_80 = true := by rfl

def hp1Cert_p27_2_92 : List CertTree :=
[(B 0x45403f3b36322e2d 80 (P 0x6d67be5e5655545352504e34) (B 0x5643 30 (P 0xbca8a6a29c776866635453504744) (B 0x665344 60 (P 0x67645e5554524e4b48) (B 0x57 24 (P 0x625f5e55524e413e) D)))),(B 0x5b54504c45403f3d3b3a 60 (P 0xb8a96f605d58574e4948) (B 0x6f60 24 (P 0x5d5856554d493e) D)),(P 0x5d58),(B 0x685b5453504f4c4745 60 (P 0x5748) D),(B 0x635453464544 60 (P 0x57564b4842) D),(B 0x5d555453504e3a37363432 17 (P 0xa9736758) (B 0x645b584f 32 (B 0x5e 44 D (P 0x7f)) (P 0x675e)))]

theorem checkHp1_p27_2_92 : checkKAll (27) (121) 2 92 (Nat.land 0x100100021844908141020024 (rangeMask 2 92)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 92)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_2_92 = true := by rfl

def hp0Cert_p27_2 : List (List CertTree) := [hp1Cert_p27_2_24,hp1Cert_p27_2_30,hp1Cert_p27_2_32,hp1Cert_p27_2_39,hp1Cert_p27_2_44,hp1Cert_p27_2_47,hp1Cert_p27_2_50,hp1Cert_p27_2_54,hp1Cert_p27_2_59,hp1Cert_p27_2_60,hp1Cert_p27_2_65,hp1Cert_p27_2_80,hp1Cert_p27_2_92]

theorem checkHp0_p27_2 : checkHp0Cert (27) 0x100100021844908141020024 2 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [5,17,24,30,32,39,44,47,50,54,59,60,65,80,92] hp0Cert_p27_2 = true := by
  unfold hp0Cert_p27_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_2_92 ?_
  rfl

def hp1Cert_p27_5_24 : List CertTree :=
[(K 0x827d7c7b76726f6c)]

theorem checkHp1_p27_5_24 : checkKAll (27) (56) 5 24 (Nat.land 0x100100021844908141020024 (rangeMask 5 24)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_24 = true := by rfl

def hp1Cert_p27_5_30 : List CertTree :=
[]

theorem checkHp1_p27_5_30 : checkKAll (27) (62) 5 30 (Nat.land 0x100100021844908141020024 (rangeMask 5 30)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_30 = true := by rfl

def hp1Cert_p27_5_39 : List CertTree :=
[(P 0x7f7d7c7570),(P 0x737270),(P 0x7c7875706d)]

theorem checkHp1_p27_5_39 : checkKAll (27) (71) 5 39 (Nat.land 0x100100021844908141020024 (rangeMask 5 39)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 39)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 39)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_39 = true := by rfl

def hp1Cert_p27_5_44 : List CertTree :=
[(P 0x837d7a7271706c6b6a6763),(P 0x7f78777574706a67),(P 0x83706f6b6a6766)]

theorem checkHp1_p27_5_44 : checkKAll (27) (76) 5 44 (Nat.land 0x100100021844908141020024 (rangeMask 5 44)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_44 = true := by rfl

def hp1Cert_p27_5_47 : List CertTree :=
[(P 0x7673726d6a68676664605e),(K 0x807a716d6b6867646360),(P 0x837f6d68676663),(P 0x7f746d6a686766645f5e)]

theorem checkHp1_p27_5_47 : checkKAll (27) (79) 5 47 (Nat.land 0x100100021844908141020024 (rangeMask 5 47)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 47)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_47 = true := by rfl

def hp1Cert_p27_5_50 : List CertTree :=
[(B 0x827b73726e6461605e5857 24 (B 0x635c 30 (P 0x5d) (X 0 (LeafCert.inLossNotExtra [2] [(47,[(-15,-1)])] [47] [[(2,1),(14,1),(21,1),(35,1),(47,2),(54,1),(80,1)]]))) D),(B 0x7d7b726e6d6a65646361605e 30 (P 0x5d) (K 0)),(P 0x7a756d6a6665),(B 0x7f6e6a66656461605e5857555251 24 (P 0x76635c) D),(B 0x7d6e6d6867615c57 24 (P 0x65) D)]

theorem checkHp1_p27_5_50 : checkKAll (27) (82) 5 50 (Nat.land 0x100100021844908141020024 (rangeMask 5 50)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_50 = true := by rfl

def hp1Cert_p27_5_54 : List CertTree :=
[(B 0x7c66615e 24 (P 0x6b64) D),(P 0x85827c75726d676661),(P 0x7270),(B 0x9b91837d6d66615f5e 17 (P 0x765d) (P 0x7b755d)),(P 0x7a6f6e)]

theorem checkHp1_p27_5_54 : checkKAll (27) (86) 5 54 (Nat.land 0x100100021844908141020024 (rangeMask 5 54)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_54 = true := by rfl

def hp1Cert_p27_5_59 : List CertTree :=
[(P 0x76726a67666463615c5b),(P 0x7f7d7b74726a676561605f),(B 0x77726d6a6763615e5b 24 (P 0x7f7b5c) D),(P 0x7672706d67666463615c),(B 0x6e61605753 24 (P 0x847d7b725c) D),(B 0x77665c57545352 24 (P 0x5f) D)]

theorem checkHp1_p27_5_59 : checkKAll (27) (91) 5 59 (Nat.land 0x100100021844908141020024 (rangeMask 5 59)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 59)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 59)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_59 = true := by rfl

def hp1Cert_p27_5_60 : List CertTree :=
[(P 0xa678726f666360),(P 0x7f7d7b736967656463605e),(P 0x6f6a69),(B 0x867c6f676463605e5a 24 (P 0x7f5b) (B 0x5b 30 (P 0x61) (B 0x66 39 D (K 0)))),(P 0x716f6d6966),(B 0x786e69605c5a57 30 (P 0x7a716661) (P 0x807f7e7b666361)),(B 0x786f6966605d5b5a 24 (P 0x65) (B 0x84 17 (P 0x706c) (P 0x766c))),(B 0xa07769605a5753514f4c4b 17 (P 0x6f676665635b54) (B 0xaa86 30 (P 0x706f666562) (B 0x8066 50 (P 0x756e52) (B 0x6552 39 D (B 0 24 (P 0x6a5b) (B 0x5b 47 (P 0x55) (B 0 54 D (B 0 44 (X 0x67 (LeafCert.inLossNotExtra [11] [(65,[(-33,-1)])] [65] [[(11,1),(26,1),(50,1),(65,2),(66,1),(80,1),(81,1)]])) (K 0x6758)))))))))]

theorem checkHp1_p27_5_60 : checkKAll (27) (92) 5 60 (Nat.land 0x100100021844908141020024 (rangeMask 5 60)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 60)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_60 = true := by rfl

def hp1Cert_p27_5_65 : List CertTree :=
[(B 0x86725e5b57514f48 24 (P 0x847e7b7a7163564d) D),(P 0x84827f7d7b7a73726e64605f5b5756555251),(B 0x7d68605b57555251 24 (P 0x847b7672716d6a5f564d) D),(B 0x7a6e605751 47 (P 0x6764615f5b554c) (P 0x9d7b67ac9785848273645f5b55)),(B 0x776e5f57565251 17 D (P 0x8255)),(B 0x786e69605f5a57514d4c 54 (P 0x5d5b) (B 0x4e 17 (P 0x5e5b544f) (B 0x4f 30 (P 0xb1836b6662) (B 0x7166 59 (P 0x58) (B 0x49 44 (P 0x58) (B 0x7a6f67 50 (P 0x61) (B 0x52 24 (P 0x7f56) (B 0x56 39 D (B 0 47 (P 0x55) (K 0))))))))))]

theorem checkHp1_p27_5_65 : checkKAll (27) (97) 5 65 (Nat.land 0x100100021844908141020024 (rangeMask 5 65)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_65 = true := by rfl

def hp1Cert_p27_5_80 : List CertTree :=
[(B 0x5e504f484743423d39 54 (P 0xb1736664625d5145) (B 0x6651 60 (P 0xaba186786f6360573f) (B 0x57 24 (B 0x84736bbb6362563e 65 (P 0x5b463a) (B 0x463a 47 (P 0x6d) (B 0x5f 50 D (B 0x58 30 (P 0x44) (B 0 39 (P 0x4d) (B 0 59 (P 0x40) (K 0))))))) D))),(B 0x575651504847464342 39 (P 0x9b7d7a746e634d) (B 0x635e5b4d 30 (P 0x44) (B 0x846b65 44 (P 0x704f) (B 0x4f 60 (P 0x3f) (B 0x60 50 (P 0x49) (B 0 54 D (B 0x58 59 (P 0x40) (B 0 47 (X 0x55 (LeafCert.inLossNotExtra [2] [(77,[(-45,-1)])] [77] [[(2,1),(21,1),(35,1),(44,1),(54,1),(77,2),(110,1)]])) (K 0x554c))))))))),(P 0x6b6662605f5e5b),(B 0x51504847464342 54 (P 0x6766625e5d5b5545) (B 0x66 30 (P 0x65635e5c5b5544) (B 0x6b 50 (P 0xb5a9a67f5f5c49) (B 0x5e5b49 24 (P 0x847a656358563e) (B 0x5f3e 60 (P 0x626057553f) D)))))]

theorem checkHp1_p27_5_80 : checkKAll (27) (112) 5 80 (Nat.land 0x100100021844908141020024 (rangeMask 5 80)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 80)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_80 = true := by rfl

def hp1Cert_p27_5_92 : List CertTree :=
[(B 0x635e5b565352504f4948464342403b3a39 59 (P 0x7f726d) (P 0x7f4c)),(B 0x7768666357534f494847 54 (P 0x5c51) (P 0x7251)),(B 0x665e53504f4948464342403b3a39 44 (P 0x52) (B 0x5b52 39 (P 0x4d) (P 0x7360)))]

theorem checkHp1_p27_5_92 : checkKAll (27) (124) 5 92 (Nat.land 0x100100021844908141020024 (rangeMask 5 92)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 92)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 92)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_5_92 = true := by rfl

def hp0Cert_p27_5 : List (List CertTree) := [hp1Cert_p27_5_24,hp1Cert_p27_5_30,hp1Cert_p27_5_39,hp1Cert_p27_5_44,hp1Cert_p27_5_47,hp1Cert_p27_5_50,hp1Cert_p27_5_54,hp1Cert_p27_5_59,hp1Cert_p27_5_60,hp1Cert_p27_5_65,hp1Cert_p27_5_80,hp1Cert_p27_5_92]

theorem checkHp0_p27_5 : checkHp0Cert (27) 0x100100021844908141020024 5 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [17,24,30,32,39,44,47,50,54,59,60,65,80,92] hp0Cert_p27_5 = true := by
  unfold hp0Cert_p27_5
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_30 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_5_92 ?_
  rfl

def hp1Cert_p27_17_24 : List CertTree :=
[]

theorem checkHp1_p27_17_24 : checkKAll (27) (68) 17 24 (Nat.land 0x100100021844908141020024 (rangeMask 17 24)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 24)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_24 = true := by rfl

def hp1Cert_p27_17_30 : List CertTree :=
[(P 0x6b6a696664)]

theorem checkHp1_p27_17_30 : checkKAll (27) (74) 17 30 (Nat.land 0x100100021844908141020024 (rangeMask 17 30)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 30)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 30)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_30 = true := by rfl

def hp1Cert_p27_17_32 : List CertTree :=
[(P 0x686766605e)]

theorem checkHp1_p27_17_32 : checkKAll (27) (76) 17 32 (Nat.land 0x100100021844908141020024 (rangeMask 17 32)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 32)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_32 = true := by rfl

def hp1Cert_p27_17_39 : List CertTree :=
[(P 0x7d7a766b6762605e),(P 0x61605e)]

theorem checkHp1_p27_17_39 : checkKAll (27) (83) 17 39 (Nat.land 0x100100021844908141020024 (rangeMask 17 39)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 39)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_39 = true := by rfl

def hp1Cert_p27_17_47 : List CertTree :=
[(P 0x7e7d73716d6c6b6a686463)]

theorem checkHp1_p27_17_47 : checkKAll (27) (91) 17 47 (Nat.land 0x100100021844908141020024 (rangeMask 17 47)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 47)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_47 = true := by rfl

def hp1Cert_p27_17_50 : List CertTree :=
[(B 0x846c6a6563615e5d 32 (P 0x80736e) (B 0x7e766e64 39 (P 0x60) (B 0x67 30 (P 0x62) (X 0 (LeafCert.inLossNotExtra [14] [(47,[(4,-1)])] [47] [[(14,1),(21,1),(47,2),(54,1),(80,1)]]))))),(B 0x836855524f4e 24 (P 0x6b50) D)]

theorem checkHp1_p27_17_50 : checkKAll (27) (94) 17 50 (Nat.land 0x100100021844908141020024 (rangeMask 17 50)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 50)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_50 = true := by rfl

def hp1Cert_p27_17_54 : List CertTree :=
[(P 0x7e7673716c6b665c58),(P 0x7e7775727068666563605e),(P 0x8b84817c75726a67666361605e),(P 0x82817c7a75726a67666361605e),(B 0x766e5cb8a76f6561605e514f4e 24 (P 0x50) D)]

theorem checkHp1_p27_17_54 : checkKAll (27) (98) 17 54 (Nat.land 0x100100021844908141020024 (rangeMask 17 54)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 54)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_54 = true := by rfl

def hp1Cert_p27_17_59 : List CertTree :=
[(P 0x7e706f6d6c),(P 0x8071a9a0988f86787763605e5853)]

theorem checkHp1_p27_17_59 : checkKAll (27) (103) 17 59 (Nat.land 0x100100021844908141020024 (rangeMask 17 59)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 59)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_59 = true := by rfl

def hp1Cert_p27_17_60 : List CertTree :=
[(P 0x817d7a786f6b),(P 0x777671706f),(P 0x71),(P 0x787671706f),(B 0x7c786f 30 (P 0x978370) (P 0x7f70)),(P 0x99866f6d6c60)]

theorem checkHp1_p27_17_60 : checkKAll (27) (104) 17 60 (Nat.land 0x100100021844908141020024 (rangeMask 17 60)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 60)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_60 = true := by rfl

def hp1Cert_p27_17_65 : List CertTree :=
[(B 0x6c5e5d5b5654524f4e 54 (P 0x7a7573636251) (B 0x847a63 39 (P 0x60) (B 0xa3816f 47 (P 0x80735f58) (B 0x5f58 32 (B 0x7e 30 (P 0x53) (B 0 50 (X 0x6755 LeafCert.inExtraK0) (X 0x6755 LeafCert.inExtraK0))) (P 0x6e))))),(B 0x6d6c615e5d 24 (P 0x7e7a736f5f5c) D),(B 0x786f60 59 (P 0x866d6c5e) (B 0x7f6b5e 32 D (B 0x6c 47 (P 0x8371) (P 0x8371))))]

theorem checkHp1_p27_17_65 : checkKAll (27) (109) 17 65 (Nat.land 0x100100021844908141020024 (rangeMask 17 65)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 65)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_65 = true := by rfl

def hp1Cert_p27_17_80 : List CertTree :=
[(B 0x54504f4e49474543 30 (P 0x656463625644) (B 0 60 (P 0x99908a847a786f6b64625d5b4b) (B 0x6c625d 59 (P 0x706f6d6b645e5b534c) (B 0x5e5b4c 54 (B 0x7d6b646351 47 (B 0 32 D (B 0 39 D (B 0 50 (B 0 65 D (K 0)) (P 0x67)))) (P 0x71)) (B 0x6b63 39 (P 0x6f6460) (B 0x9c816f 47 (P 0x80) (B 0x5f 50 D (B 0x58 32 (B 0x7e 65 (X 0x46 LeafCert.inExtraK0) (P 0x6e46)) (B 0x7e 65 (P 0x6e46) (K 0x46)))))))))),(B 0x7b736a635f5e5d5b54504f4e4c4947 60 (P 0x4b) D),(B 0x786f6b6462 39 (P 0x9b84815f) (P 0x71705f)),(B 0x635f5e5d54504f4e4947 60 (P 0x4b) D)]

theorem checkHp1_p27_17_80 : checkKAll (27) (124) 17 80 (Nat.land 0x100100021844908141020024 (rangeMask 17 80)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 80)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_80 = true := by rfl

def hp1Cert_p27_17_92 : List CertTree :=
[(P 0x6c6764635f5d58),(B 0x775f5b5453504f4e4c4745 54 (P 0x99836a5d5c) (P 0x756a5d)),(B 0x6a5f5b565453504f4e4c49 47 (P 0xaf9a827b6d55) (P 0x827c6d55)),(P 0x726e6a5e5d56555453),(P 0x736d6a67635e56),(B 0x5f5d 32 (P 0x6764) (P 0x67645e))]

theorem checkHp1_p27_17_92 : checkKAll (27) (136) 17 92 (Nat.land 0x100100021844908141020024 (rangeMask 17 92)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 92)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_17_92 = true := by rfl

def hp0Cert_p27_17 : List (List CertTree) := [hp1Cert_p27_17_24,hp1Cert_p27_17_30,hp1Cert_p27_17_32,hp1Cert_p27_17_39,hp1Cert_p27_17_47,hp1Cert_p27_17_50,hp1Cert_p27_17_54,hp1Cert_p27_17_59,hp1Cert_p27_17_60,hp1Cert_p27_17_65,hp1Cert_p27_17_80,hp1Cert_p27_17_92]

theorem checkHp0_p27_17 : checkHp0Cert (27) 0x100100021844908141020024 17 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [24,30,32,39,44,47,50,54,59,60,65,80,92] hp0Cert_p27_17 = true := by
  unfold hp0Cert_p27_17
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_39 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_17_92 ?_
  rfl

def hp1Cert_p27_24_32 : List CertTree :=
[]

theorem checkHp1_p27_24_32 : checkKAll (27) (83) 24 32 (Nat.land 0x100100021844908141020024 (rangeMask 24 32)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_32 = true := by rfl

def hp1Cert_p27_24_44 : List CertTree :=
[(P 0x787471),(P 0x7776746e6b),(P 0x756c6b)]

theorem checkHp1_p27_24_44 : checkKAll (27) (95) 24 44 (Nat.land 0x100100021844908141020024 (rangeMask 24 44)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_44 = true := by rfl

def hp1Cert_p27_24_47 : List CertTree :=
[(P 0x817b7877706b6665615f5c),(P 0x6e6d6c6b6a68),(P 0x6e6d6c6b6a68),(B 0x9e9b95928f848381807a74716d6b68625f5c58565550 30 (P 0x6661) (P 0x5b52))]

theorem checkHp1_p27_24_47 : checkKAll (27) (98) 24 47 (Nat.land 0x100100021844908141020024 (rangeMask 24 47)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 47)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_47 = true := by rfl

def hp1Cert_p27_24_50 : List CertTree :=
[(P 0x7871706e6b6968666562615c585655),(P 0x9784807d7b726e6d6c65),(P 0x726f),(B 0xa18f868584837f7d7874706d696562615c585655 32 (P 0x6e) (P 0x64)),(B 0x848381807d716e6b68655f5c 30 (B 0x61 44 (P 0x6a5e5b) (P 0x6d69)) (P 0xa17b61))]

theorem checkHp1_p27_24_50 : checkKAll (27) (101) 24 50 (Nat.land 0x100100021844908141020024 (rangeMask 24 50)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_50 = true := by rfl

def hp1Cert_p27_24_54 : List CertTree :=
[(P 0x7d7573),(P 0x817573)]

theorem checkHp1_p27_24_54 : checkKAll (27) (105) 24 54 (Nat.land 0x100100021844908141020024 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_54 = true := by rfl

def hp1Cert_p27_24_59 : List CertTree :=
[(B 0x866b65625f5c53504d 44 (P 0xb5adac8f8481807c7b7a7874695e) (B 0x76ad837870695e 47 (P 0x7c) (P 0x71))),(P 0x7f7473706f6d6b605f5e5c),(P 0x7a7473706f6d6b605f5e5c),(P 0x63615f5e5c5a58555350),(P 0x978584807d77756e6d6662615e5d5c5553504d),(P 0x8075736f6d6664)]

theorem checkHp1_p27_24_59 : checkKAll (27) (110) 24 59 (Nat.land 0x100100021844908141020024 (rangeMask 24 59)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 59)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_59 = true := by rfl

def hp1Cert_p27_24_60 : List CertTree :=
[(P 0x706f6b),(B 0x6f 39 D (P 0x8573)),(P 0x7a7874736f6c),(P 0x7b76),(P 0x75736e6c69),(P 0x7f7d6f6b),(B 0x86776c6964605f5d 30 D (B 0x62 39 (P 0x6a) (P 0x807e746a)))]

theorem checkHp1_p27_24_60 : checkKAll (27) (111) 24 60 (Nat.land 0x100100021844908141020024 (rangeMask 24 60)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 60)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_60 = true := by rfl

def hp1Cert_p27_24_65 : List CertTree :=
[(B 0x8d867d7a716e6b65625f5c56534d4c 44 (P 0x696157) (B 0x84817e7b7870 47 (P 0x5a55) (P 0x6655))),(B 0x827b6c65635e5d5b56 54 (P 0x7a6a58) (B 0x7a72 39 (P 0x6f6b) (B 0x7e 44 (P 0x7361) (B 0 47 (B 0xae8071 50 D (X 0x5c LeafCert.inExtraK0)) (B 0x805f 50 (X 0x675c LeafCert.inExtraK0) (X 0x67645c LeafCert.inExtraK0)))))),(P 0x70a69e7e7d7a756e5d56),(P 0x6b),(B 0xa9817b7a6d6c685a56 39 D (P 0x807c766e)),(B 0xa69e7e7d7a756e5d56 47 (P 0x68) (P 0x705f)),(P 0x7a756f6360),(P 0x8b86847a77706d6562615f5c4f4d4c),(B 0x69605f5756 50 (P 0x756e67) (B 0 54 (P 0x9b7f7e7d7a6f) (B 0x7d 39 (P 0x746e65) (B 0x846e 47 (B 0x7a766f68 32 (P 0x67) (P 0x7b)) (P 0xa88371)))))]

theorem checkHp1_p27_24_65 : checkKAll (27) (116) 24 65 (Nat.land 0x100100021844908141020024 (rangeMask 24 65)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_65 = true := by rfl

def hp1Cert_p27_24_80 : List CertTree :=
[(B 0x9c7765625f5c5655504d4c 47 (P 0x7c7b76615a) (B 0xaca27c7b 59 (B 0x70 44 D (P 0x78)) (P 0x7a70))),(B 0x65635d5b5654504c4b47 54 (B 0x7d726b6260 47 D (P 0x8d827b)) (B 0x726b 39 (P 0x6f) (B 0 50 (B 0x7e7d6a625c 44 (P 0x78) (P 0x7c)) (B 0x7ba17e7d58 65 (B 0x824d 44 (P 0x61) (B 0 60 (P 0x52) (B 0 47 (X 0x6755 LeafCert.inExtraK0) (X 0x5f55 LeafCert.inExtraK0)))) (P 0x6e4d))))),(B 0x816e6556504d4947 47 (B 0xb8b2a97b7a726c635f5a4e 44 D (P 0x8583)) (B 0x6c5f 59 (B 0x8f84807a7877716b626153 50 D (B 0 54 D (B 0 44 (B 0 60 (K 0) (P 0x4b)) (P 0x60)))) (B 0x4c 44 (P 0x8f8b85847a736b696261) (B 0 60 (P 0x6b60524b) (B 0x62 54 (B 0x7a6b5b 50 (P 0x80736f55) (P 0x6f585551)) (B 0x85847a6b60 50 (P 0x6f) (P 0x7e73))))))),(P 0x998a86786f6b),(B 0x93817b726c6b65635a56 44 (P 0x76) (B 0x767162 39 (P 0x64) (B 0x64 50 (P 0x73) (B 0 54 D (X 0 (LeafCert.inLossNotExtra [21] [(77,[(-26,-1)])] [77] [[(21,1),(44,1),(54,1),(77,2),(110,1)]])))))),(P 0x6b5c),(P 0x6b5c),(B 0x6bc095867765625350 47 (P 0x674e) (P 0x858280706d5a58)),(B 0x78706f6b 47 (P 0x67) (P 0x998376)),(B 0x6e6556504d4947 47 (B 0x64b8817b7a726c635f5a4e 50 D (P 0x67)) (B 0xa17d5f 59 (B 0x84807e7a7877716b626153 50 D (B 0 54 D (P 0x55))) (B 0x4c 44 (P 0x7e7a78736b696261) (B 0 60 (P 0x6b60524b) (B 0x98847aa27662 54 (B 0 50 (P 0xb88f8280736f) (P 0x6f51)) (B 0x60 50 (P 0x6f) (P 0x7e73)))))))]

theorem checkHp1_p27_24_80 : checkKAll (27) (131) 24 80 (Nat.land 0x100100021844908141020024 (rangeMask 24 80)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 80)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_80 = true := by rfl

def hp1Cert_p27_24_92 : List CertTree :=
[(B 0x77625f5c56534f4d4c4441403e 39 (P 0x46) (P 0x75746e52)),(P 0x73726c67645f),(P 0x6e6564625f5e5c),(P 0x5d5c56),(B 0x6e6b625f5e56534f4d4c4944 47 (P 0x4e) (P 0xa9a8a67b))]

theorem checkHp1_p27_24_92 : checkKAll (27) (143) 24 92 (Nat.land 0x100100021844908141020024 (rangeMask 24 92)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 92)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 92)) (27))))) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) hp1Cert_p27_24_92 = true := by rfl

def hp0Cert_p27_24 : List (List CertTree) := [hp1Cert_p27_24_32,hp1Cert_p27_24_44,hp1Cert_p27_24_47,hp1Cert_p27_24_50,hp1Cert_p27_24_54,hp1Cert_p27_24_59,hp1Cert_p27_24_60,hp1Cert_p27_24_65,hp1Cert_p27_24_80,hp1Cert_p27_24_92]

theorem checkHp0_p27_24 : checkHp0Cert (27) 0x100100021844908141020024 24 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [30,32,39,44,47,50,54,59,60,65,80,92] hp0Cert_p27_24 = true := by
  unfold hp0Cert_p27_24
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_32 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_59 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p27_24_92 ?_
  rfl

def hp0Cert_p27_30 : List (List CertTree) :=
[[(K 0x7e777371706f6c6a6865646261),(P 0x6664615d),(B 0x866c6968655d5a5756 47 (P 0x7d735f) (B 0x7364 39 (P 0x5b) (B 0 54 (P 0x7658) (B 0x6b 50 (P 0x7a5c) (B 0 44 (X 0x706f626160 (LeafCert.inExtraNotLoss 0x180010004000c000800200000 1 [(-8,-1)])) (K 0x807e706f626160))))))],[(B 0x73 39 D (B 0 44 D (B 0 47 (P 0x7c) (B 0 50 (B 0 54 (P 0x76) (B 0 59 (P 0x71) (X 0 LeafCert.inExtraK0))) (P 0x7a)))))],[(P 0x9b9a817a7774716e6865645f5c565553),(B 0x78625750 59 D (P 0x71)),(P 0x6e6b686564615b58),(B 0xb2a39a8680786d6865615f5e55 50 D D),(B 0xb199847f7e7a6c686564615f5d55 54 (P 0x56) (B 0x6a 59 (K 0x5b53) (K 0x5b53))),(B 0x6865645f5c5b 54 (P 0x747361) (B 0x8361 59 (P 0x706b) (B 0x71 47 (P 0x6d) (B 0 60 (B 0 50 (P 0x70) (X 0x7f7a LeafCert.inExtraK0)) D))))],[(P 0x68),(B 0x6e68625e5c5b5853 60 (B 0x84 44 (P 0x6f6a61) (P 0x6a6561)) D),(P 0x6e686562605f5e5b53),(P 0x7c7665),(P 0x75706e6d6b68675f5e5d5b),(P 0x736f6d6b685f5e),(P 0x6e6d6b6a6766),(P 0x6b68676564),(B 0x77685f53504f4c 60 (B 0x716e65625e5b 44 (P 0x61) (P 0x73)) D)]]

theorem checkHp0_p27_30 : checkHp0Cert (27) 0x100100021844908141020024 30 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [32,39,44,47,50,54,59,60,65,80,92] hp0Cert_p27_30 = true := by rfl

def hp0Cert_p27_32 : List (List CertTree) :=
[[(P 0x817a7574716f6e6963605e544d48),(P 0x74726b6a63605e5b4f),(P 0x74737271706f6d6c69676463605e5b5a),(P 0x7e7d5d51),(B 0x726f6d6c 44 (P 0x787470) (P 0x86847f70))],[(B 0x69635e56544e 39 (P 0xada3988481746f4d) (P 0x807a716f6e6d625f4d))],[(B 0x816d63625f5e5d 60 (P 0x69) D),(B 0x859782817b726d6c635f5e5d5b 50 (P 0x6a) (P 0x58)),(B 0x6d635f5e5d 47 D (P 0x73716b64)),(P 0x716d),(B 0x9381807b6d6a635f5e5d5b 60 (P 0x5a) D)],[(P 0x816e6c635e5d565453),(B 0x7f7b73676564635f5e5d55545350 47 D (P 0x704f)),(P 0x7c736764b8827b65635f5e5d58545350),(P 0x6f6c6766645f5e5d),(P 0x6967),(P 0x5855545350)]]

theorem checkHp0_p27_32 : checkHp0Cert (27) 0x100100021844908141020024 32 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [39,44,47,50,54,59,60,65,80,92] hp0Cert_p27_32 = true := by rfl

def hp0Cert_p27_39 : List (List CertTree) :=
[[(P 0x988a86847f78716f6e6c6b625b),(B 0x7b7a787674737271706f6e6b696563605f5b 50 D (X 0x5d LeafCert.inExtraK0)),(P 0x7271706c6b6a696665605f5d),(B 0x8677746e6c695f5d 50 (P 0x65) (B 0x9c857e 44 (P 0x767060) (B 0x9a937f6f60 47 D (B 0 54 D (K 0)))))],[(B 0x7b745f5b56 44 (P 0x78) D),(P 0x726f6e6b6a6665645c5b),(P 0x635c5b),(B 0x9c77746e6b5e5c5b 44 (P 0x7f78) D),(B 0x8478625756 47 (P 0x76) (P 0x8076))],[(B 0x69625f58574d 60 (B 0x837860 59 (P 0x84807f7e7371705c) (B 0x9c866f 50 (P 0x52) (P 0x847f7a747065))) D),(B 0x807c7b726c65 60 (P 0x78) D),(P 0x7a7571706f5d5855),(P 0x757473716e6b605f5c5856),(B 0x9d9c9a86847e7a746f6564625f 54 D (K 0x6e)),(P 0x757473716e6b605f5c5856)],[(P 0x6e6b),(P 0x7d7c73726d6c6a635e),(P 0x665e),(P 0x716b6a67),(P 0x706b6a67)]]

theorem checkHp0_p27_39 : checkHp0Cert (27) 0x100100021844908141020024 39 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [44,47,50,54,59,60,65,80,92] hp0Cert_p27_39 = true := by rfl

def hp0Cert_p27_44 : List (List CertTree) :=
[[(B 0x80a89a8a86817e7b7872716f685e5a5752 54 (P 0xad9d746e6b63) (B 0x7a76746d6360 50 (P 0x5d) (P 0x6461))),(P 0x7f7a786e6d6c6a66646160),(P 0x7f7a786e6c636160),(B 0xb1868378776c625e5753 54 (P 0x6b655654) (B 0x7f9d7471a86b60 47 (P 0x7263) (B 0x64 50 (P 0x66) (X 0 (LeafCert.neither [66,50] [(65,[(5,1)]),(35,[(-10,-1)])] [35,65] [[(35,1),(50,1),(51,1),(80,1),(95,1),(96,1)],[(50,1),(65,2),(66,1),(80,1),(81,1)]] 0x180010000000c000800000000 1 [(-10,-3),(5,1)])))))],[(B 0x98918685817b726c69684d 60 (P 0x5a574e) D),(B 0x868378737162605f5b5a 50 D (P 0x84))],[(B 0x8d817c7b726d69625f575550 60 (P 0x59) D),(B 0x69645f5857 60 (P 0x7471706f6c6260) D),(P 0x7f7a78736b6a696462615f5e5b),(B 0x88868378746a6462605f 59 (P 0x716f6b) (P 0x807a6f6b)),(P 0x7675736b6a696462615f5e5b)],[(P 0x736e),(B 0x826e6a696765605f5e575553 59 D (P 0x85806d61)),(P 0x726a69676561605f5e57),(P 0x6461605f5e)]]

theorem checkHp0_p27_44 : checkHp0Cert (27) 0x100100021844908141020024 44 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [47,50,54,59,60,65,80,92] hp0Cert_p27_44 = true := by rfl

def hp0Cert_p27_47 : List (List CertTree) :=
[[(P 0x7470a981807f7e7d7b787372716d69),(P 0x7d61),(P 0xb1a8a7a6908281807f7e7c7b77747271706f6d696863625e5753)],[(B 0xa68f82817d7b75726e6d6c 54 (P 0x5f5c) (P 0xa3978e85837c735f)),(P 0x625f5d)],[(B 0x817c7b726d6c6a5250 60 (P 0x71) D),(P 0x7e7d7c7b6f6e6d6c63),(P 0x78726963)],[(P 0x7e7c7b75746d6c6a635f5e5a58),(P 0x786e6d6a)]]

theorem checkHp0_p27_47 : checkHp0Cert (27) 0x100100021844908141020024 47 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [50,54,59,60,65,80,92] hp0Cert_p27_47 = true := by rfl

def hp0Cert_p27_50 : List (List CertTree) :=
[[(P 0x8580)],[(P 0xa8a7a6a19e9384837c7574726e6b635f),(P 0x62605f)],[(P 0x726f6e6a66645d),(P 0x7c75),(P 0x6c6b6a6664)],[]]

theorem checkHp0_p27_50 : checkHp0Cert (27) 0x100100021844908141020024 50 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [54,59,60,65,80,92] hp0Cert_p27_50 = true := by rfl

def hp0Cert_p27_54 : List (List CertTree) :=
[[(P 0x838265605f5c)],[(P 0x83827d787366),(P 0x7f7e7d7c78746e6a6962615c)],[(P 0x807c736f6d6a67),(P 0x827f7c736d6a676564615f5e)]]

theorem checkHp0_p27_54 : checkHp0Cert (27) 0x100100021844908141020024 54 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [59,60,65,80,92] hp0Cert_p27_54 = true := by rfl

def hp0Cert_p27_59 : List (List CertTree) :=
[[],[(P 0x848382)],[(B 0x9c938d85827e777473706f66625f 65 (P 0x61) (K 0))],[(P 0x847c6f6e6d6a6766)]]

theorem checkHp0_p27_59 : checkHp0Cert (27) 0x100100021844908141020024 59 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [60,65,80,92] hp0Cert_p27_59 = true := by rfl

def hp0Cert_p27_60 : List (List CertTree) :=
[[],[(P 0x807f7a6c6b)],[(P 0x7a)]]

theorem checkHp0_p27_60 : checkHp0Cert (27) 0x100100021844908141020024 60 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [65,80,92] hp0Cert_p27_60 = true := by rfl

def hp0Cert_p27_65 : List (List CertTree) :=
[]

theorem checkHp0_p27_65 : checkHp0Cert (27) 0x100100021844908141020024 65 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [80,92] hp0Cert_p27_65 = true := by rfl

def hp0Cert_p27_80 : List (List CertTree) :=
[]

theorem checkHp0_p27_80 : checkHp0Cert (27) 0x100100021844908141020024 80 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [92] hp0Cert_p27_80 = true := by rfl

def hp0Cert_p27_92 : List (List CertTree) :=
[]

theorem checkHp0_p27_92 : checkHp0Cert (27) 0x100100021844908141020024 92 (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) [] hp0Cert_p27_92 = true := by rfl

def treeCert_p27 : List (List (List CertTree)) := [hp0Cert_p27_2,hp0Cert_p27_5,hp0Cert_p27_17,hp0Cert_p27_24,hp0Cert_p27_30,hp0Cert_p27_32,hp0Cert_p27_39,hp0Cert_p27_44,hp0Cert_p27_47,hp0Cert_p27_50,hp0Cert_p27_54,hp0Cert_p27_59,hp0Cert_p27_60,hp0Cert_p27_65,hp0Cert_p27_80,hp0Cert_p27_92]

theorem checkTree_p27 : checkForSCert (27) (inExtraK0 (27)) (inExtra (27)) (inLoss (27)) treeCert_p27 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(27 : Int))) = 0x100100021844908141020024 := by rfl
  have hA : (Nat.land 0x100100021844908141020024 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x100100021844908141020024 = [2,5,17,24,30,32,39,44,47,50,54,59,60,65,80,92] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p27
  refine checkForSCertLoop_cons checkHp0_p27_2 ?_
  refine checkForSCertLoop_cons checkHp0_p27_5 ?_
  refine checkForSCertLoop_cons checkHp0_p27_17 ?_
  refine checkForSCertLoop_cons checkHp0_p27_24 ?_
  refine checkForSCertLoop_cons checkHp0_p27_30 ?_
  refine checkForSCertLoop_cons checkHp0_p27_32 ?_
  refine checkForSCertLoop_cons checkHp0_p27_39 ?_
  refine checkForSCertLoop_cons checkHp0_p27_44 ?_
  refine checkForSCertLoop_cons checkHp0_p27_47 ?_
  refine checkForSCertLoop_cons checkHp0_p27_50 ?_
  refine checkForSCertLoop_cons checkHp0_p27_54 ?_
  refine checkForSCertLoop_cons checkHp0_p27_59 ?_
  refine checkForSCertLoop_cons checkHp0_p27_60 ?_
  refine checkForSCertLoop_cons checkHp0_p27_65 ?_
  refine checkForSCertLoop_cons checkHp0_p27_80 ?_
  refine checkForSCertLoop_cons checkHp0_p27_92 ?_
  rfl

def hp1Cert_p29_0_15 : List CertTree :=
[]

theorem checkHp1_p29_0_15 : checkKAll (29) (44) 0 15 (Nat.land 0x8200040208040040208001 (rangeMask 0 15)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 15)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_15 = true := by rfl

def hp1Cert_p29_0_21 : List CertTree :=
[(P 0x7b7876)]

theorem checkHp1_p29_0_21 : checkKAll (29) (50) 0 21 (Nat.land 0x8200040208040040208001 (rangeMask 0 21)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (peelOutside (50) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 21)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_21 = true := by rfl

def hp1Cert_p29_0_30 : List CertTree :=
[(P 0x84827c7673726a6967)]

theorem checkHp1_p29_0_30 : checkKAll (29) (59) 0 30 (Nat.land 0x8200040208040040208001 (rangeMask 0 30)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 30)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_30 = true := by rfl

def hp1Cert_p29_0_42 : List CertTree :=
[(P 0x7f7e7c7b7673726d6c6764),(P 0x8582817c7673706a6764)]

theorem checkHp1_p29_0_42 : checkKAll (29) (71) 0 42 (Nat.land 0x8200040208040040208001 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_42 = true := by rfl

def hp1Cert_p29_0_51 : List CertTree :=
[(P 0x726d6a),(P 0x726d6a),(P 0x7e6aab9c8581766d676660)]

theorem checkHp1_p29_0_51 : checkKAll (29) (80) 0 51 (Nat.land 0x8200040208040040208001 (rangeMask 0 51)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 51)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_51 = true := by rfl

def hp1Cert_p29_0_57 : List CertTree :=
[(B 0x9c7f6f67645e5d5b55 30 (P 0x81767260) (P 0x6360)),(B 0x9d877c736a675e5b 30 (P 0x63) (B 0x7560 15 (P 0x7e) (P 0x69))),(P 0x91828173ab7b706a6967),(B 0x9c7f6f6c67645e5d5b55 30 (P 0x63) (P 0x7e7c767260)),(B 0x6d6766605e5b5a5755514f4e4c 30 (P 0x6c6a64) (P 0x8173ab7b6c))]

theorem checkHp1_p29_0_57 : checkKAll (29) (86) 0 57 (Nat.land 0x8200040208040040208001 (rangeMask 0 57)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_57 = true := by rfl

def hp1Cert_p29_0_66 : List CertTree :=
[(P 0x72696663605e5d),(B 0x7066605e5b 15 (P 0x736a) (P 0x9c908278)),(P 0x696664),(P 0x766f6d66605e),(P 0x72696663605e5d),(B 0xba6766605e57514f 21 (B 0x736a5b5a 30 (P 0x63) (P 0x6c)) (P 0x7872aca6a37e5a))]

theorem checkHp1_p29_0_66 : checkKAll (29) (95) 0 66 (Nat.land 0x8200040208040040208001 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_66 = true := by rfl

def hp1Cert_p29_0_81 : List CertTree :=
[(P 0x6963605d5a57),(B 0x614f4c494846 15 (P 0x63605a575551) (B 0xa8846a55 57 (P 0x6f635e4e45) (P 0x7c7873635e4e))),(P 0x736a696764615b554f4e4c),(P 0x67615e5d5b5a57),(P 0x736a696764615b554f4e4c),(P 0xa076675b5a574f),(P 0x6963605d5a57)]

theorem checkHp1_p29_0_81 : checkKAll (29) (110) 0 81 (Nat.land 0x8200040208040040208001 (rangeMask 0 81)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 81)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_81 = true := by rfl

def hp1Cert_p29_0_87 : List CertTree :=
[(B 0x6c5d584f4e49464540 21 (B 0x544c 66 (P 0xafa684725542) (B 0x42 51 (P 0x67b1ac785551) (P 0xb5aba6847c7851))) (B 0 42 (P 0x69bbaba89c817fbab461) (B 0 66 (P 0x696663605a57544c42) (B 0xbeaf844c42 51 (B 0x736955 57 D (P 0xab87)) (B 0x69 57 (B 0 30 (P 0xbaac9c81) (P 0x7e7270)) (B 0xba7f 30 (P 0x736463) (P 0x726463))))))),(B 0x84705b58544f4e4c494645 42 (P 0x6d6a5a57) (P 0x78766a5a)),(P 0x706c675d58),(P 0x605d5854),(P 0x706c675d58),(B 0xb59984705b58544f4e4c494645 42 (P 0x6d6a) (P 0x786a)),(B 0xbb756f61605a514e4c49393736 42 (P 0x7f7e6d) (B 0xbab47e 15 (P 0x5d) (P 0x645d)))]

theorem checkHp1_p29_0_87 : checkKAll (29) (116) 0 87 (Nat.land 0x8200040208040040208001 (rangeMask 0 87)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_0_87 = true := by rfl

def hp0Cert_p29_0 : List (List CertTree) := [hp1Cert_p29_0_15,hp1Cert_p29_0_21,hp1Cert_p29_0_30,hp1Cert_p29_0_42,hp1Cert_p29_0_51,hp1Cert_p29_0_57,hp1Cert_p29_0_66,hp1Cert_p29_0_81,hp1Cert_p29_0_87]

theorem checkHp0_p29_0 : checkHp0Cert (29) 0x8200040208040040208001 0 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [15,21,30,42,51,57,66,81,87] hp0Cert_p29_0 = true := by
  unfold hp0Cert_p29_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_0_87 ?_
  rfl

def hp1Cert_p29_15_21 : List CertTree :=
[]

theorem checkHp1_p29_15_21 : checkKAll (29) (65) 15 21 (Nat.land 0x8200040208040040208001 (rangeMask 15 21)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 21)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_21 = true := by rfl

def hp1Cert_p29_15_30 : List CertTree :=
[(P 0x97918482817b7675726f6c696664)]

theorem checkHp1_p29_15_30 : checkKAll (29) (74) 15 30 (Nat.land 0x8200040208040040208001 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_30 = true := by rfl

def hp1Cert_p29_15_42 : List CertTree :=
[(B 0xa08584827c766d6a645d5b 30 (X 0x7b78 LeafCert.inExtraK0) (P 0x75726c69)),(P 0x9d918785828178767573706f696463)]

theorem checkHp1_p29_15_42 : checkKAll (29) (86) 15 42 (Nat.land 0x8200040208040040208001 (rangeMask 15 42)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 42)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_42 = true := by rfl

def hp1Cert_p29_15_51 : List CertTree :=
[(P 0x817f75706f6a),(P 0x787573726f6d6c6a696664),(P 0x8785817f7c76756f6d6660)]

theorem checkHp1_p29_15_51 : checkKAll (29) (95) 15 51 (Nat.land 0x8200040208040040208001 (rangeMask 15 51)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 51)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_51 = true := by rfl

def hp1Cert_p29_15_57 : List CertTree :=
[(P 0xb59a87858482817c7673706a67645e5b5855514e),(B 0x827eafa585847b73706f6c67645e5855 21 (P 0x63) (P 0x6963)),(B 0xa08576b4b29f7b736c67645e5855 21 (P 0x7872605a) (K 0x817269635a)),(B 0x76756a6764605e5b5a585755514e 42 (P 0x81736f) (B 0x8781 30 (X 0x73635d LeafCert.inExtraK0) (K 0x7372635d)))]

theorem checkHp1_p29_15_57 : checkKAll (29) (101) 15 57 (Nat.land 0x8200040208040040208001 (rangeMask 15 57)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 57)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_57 = true := by rfl

def hp1Cert_p29_15_66 : List CertTree :=
[(B 0xb17064615b58554f4948 57 (P 0x9a979187858482817f766d6a674e) (B 0x4e45 42 (P 0xb5a39d87858482766d6a5d57) (B 0xa58476726f6c5d5a57 30 (P 0x7e66) (P 0xa282817e)))),(P 0x73706f6d6a696664635e5b5a585755),(B 0x76706d6a5e5d5b5a585755 30 (P 0x6360) (K 0x85826c696460)),(P 0x7c736d6c6a696664635e5b5a585755),(B 0xb1766a675b5a5855514e4c4948 42 (P 0x72a087857f7e736d6457) (B 0x7f7b6f6657 30 (P 0x6d69645d) (B 0x6d695d 51 D (K 0x64))))]

theorem checkHp1_p29_15_66 : checkKAll (29) (110) 15 66 (Nat.land 0x8200040208040040208001 (rangeMask 15 66)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 66)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_66 = true := by rfl

def hp1Cert_p29_15_81 : List CertTree :=
[(B 0xb4b1ab8475615857554f4e4c 51 (P 0x81706a69) (B 0x69 42 (P 0x6c6360) (P 0x9782))),(P 0x6f646361),(P 0x6c6963),(B 0xa2817c6964 30 D (K 0)),(B 0x7b70 30 D (B 0xa07673 42 D (B 0 51 (K 0x6463) (K 0x6463)))),(P 0x6f646361)]

theorem checkHp1_p29_15_81 : checkKAll (29) (125) 15 81 (Nat.land 0x8200040208040040208001 (rangeMask 15 81)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 81)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_81 = true := by rfl

def hp1Cert_p29_15_87 : List CertTree :=
[(B 0xb4615d4f494645 30 (P 0x84756fbebaaca69d7b6c544b) (P 0x7e766a645ebaac72706c58544b)),(B 0x7b4946 21 (B 0x5b554f42 57 (P 0x6f6967635d4e) (B 0xb77367 66 (P 0x817f756f6a665a51) (B 0x756a5e51 42 (B 0x7264605d 51 D (X 0 LeafCert.inExtraK0)) (P 0x78645d)))) (B 0x4f42 42 (P 0x999185817f70605d5b5755524b) (B 0x6c514b 57 (B 0x72baacaba0817f7667615d4e 66 (P 0x5a) (B 0x5e 51 (P 0x78) (X 0 LeafCert.inExtraK0))) (B 0x827e735ebab7ab9d81706f675d 66 (B 0x45 51 (P 0x63) (X 0 LeafCert.inExtraK0)) (P 0x6945))))),(P 0x82817f7e7b76736c67665d58),(B 0x6c58514c49 51 (P 0x827f6a64b19c7c756d54) (B 0xb16d54 57 (P 0x7673675d554e) (B 0xb5a5817f6955c0ab7c66 21 (P 0x7263) (P 0x63)))),(B 0xaca0847569615d555451484645 30 (P 0x64) (P 0x6c64))]

theorem checkHp1_p29_15_87 : checkKAll (29) (131) 15 87 (Nat.land 0x8200040208040040208001 (rangeMask 15 87)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 87)) (29))))) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) hp1Cert_p29_15_87 = true := by rfl

def hp0Cert_p29_15 : List (List CertTree) := [hp1Cert_p29_15_21,hp1Cert_p29_15_30,hp1Cert_p29_15_42,hp1Cert_p29_15_51,hp1Cert_p29_15_57,hp1Cert_p29_15_66,hp1Cert_p29_15_81,hp1Cert_p29_15_87]

theorem checkHp0_p29_15 : checkHp0Cert (29) 0x8200040208040040208001 15 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [21,30,42,51,57,66,81,87] hp0Cert_p29_15 = true := by
  unfold hp0Cert_p29_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_21 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p29_15_87 ?_
  rfl

def hp0Cert_p29_21 : List (List CertTree) :=
[[(P 0x8785827f7c7b78766f6c6a666361605e)],[(K 0x91857f7b75706d6c6a6966646361605e5d5a5755)],[(P 0x6fb5aca39a878482817f7c76736a676664615e5b544f4e4c),(P 0x827e7c757372706d6c6a69676361605e5d5b5754),(P 0x817f7c75706f6a6966646157)],[(P 0xa99a847f7e7c73706d6a6764615e5d5b554f),(P 0xb1a5a085847c767572706d69615b),(B 0x7064615554 42 (P 0x908584817c736d6a5e57) D),(P 0xa987847f7e7c73706d6c6a6764615e5d5b55544f)],[(B 0xa59a7c736d6764615e5d5b58554f4c 42 (P 0x60) D),(B 0x7e6a64615e5d5b57554f4c 51 (P 0x7573696360) (P 0x7c767370696360)),(B 0x93847e756a615b5755514f4846 42 (P 0xa39f9485827660) D)],[(P 0x6967636154514f4e4c),(P 0x6d6a6963615d5b5a5857),(P 0x6f69636160),(P 0x6f69636160),(B 0xa6756f63615d 30 (P 0x73645e) (P 0x726c64))]]

theorem checkHp0_p29_21 : checkHp0Cert (29) 0x8200040208040040208001 21 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [30,42,51,57,66,81,87] hp0Cert_p29_21 = true := by rfl

def hp0Cert_p29_30 : List (List CertTree) :=
[[],[(P 0xa39d918785827f7c7b7875736f6d6a6766635e5d5b585755)],[(K 0x9c8582817f7876),(B 0x7c756d6a67665d5b585554 42 (X 0x8582817e7b736f5a LeafCert.inExtraK0) D)],[(P 0x817e7876706f6c),(P 0x78a07e736d6a6766645e)],[(B 0x847b675d57544f4b 51 (P 0x726c61605e52) (B 0x7e7c78736c605e5b 57 (P 0x63) (B 0x858172 66 D (K 0))))],[(B 0x72706f6c6361605b5857514e 57 (P 0x736764) (B 0x78766764 51 D (B 0 66 (P 0x6d) (P 0x5e)))),(B 0x847b675e5b5855514f4e49 42 (B 0x7e767370646057 51 D (B 0x81 57 (P 0x5d) (B 0 66 D (X 0 LeafCert.inExtraK0)))) D)]]

theorem checkHp0_p29_30 : checkHp0Cert (29) 0x8200040208040040208001 30 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [42,51,57,66,81,87] hp0Cert_p29_30 = true := by rfl

def hp0Cert_p29_42 : List (List CertTree) :=
[[],[(P 0x5452)],[(P 0x85817f7c76757372706f6d6a666463605b5a57),(P 0x7e7b767372706f6d6a6967666463605b5a57)],[(P 0x94857e7c7675736461605e5755),(P 0x767372706a6966646361605e5b),(P 0x767372706a66646361605e5b)],[(B 0xa285816f6c6463605d5b575554 66 D (B 0x7c786a 57 D (K 0))),(B 0x827873706f6c6763605d 66 (P 0x6a) (X 0 LeafCert.inExtraK0)),(P 0x6d6c),(P 0x93918478726f6c6361605d)]]

theorem checkHp0_p29_42 : checkHp0Cert (29) 0x8200040208040040208001 42 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [51,57,66,81,87] hp0Cert_p29_42 = true := by rfl

def hp0Cert_p29_51 : List (List CertTree) :=
[]

theorem checkHp0_p29_51 : checkHp0Cert (29) 0x8200040208040040208001 51 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [57,66,81,87] hp0Cert_p29_51 = true := by rfl

def hp0Cert_p29_57 : List (List CertTree) :=
[]

theorem checkHp0_p29_57 : checkHp0Cert (29) 0x8200040208040040208001 57 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [66,81,87] hp0Cert_p29_57 = true := by rfl

def hp0Cert_p29_66 : List (List CertTree) :=
[]

theorem checkHp0_p29_66 : checkHp0Cert (29) 0x8200040208040040208001 66 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [81,87] hp0Cert_p29_66 = true := by rfl

def hp0Cert_p29_81 : List (List CertTree) :=
[]

theorem checkHp0_p29_81 : checkHp0Cert (29) 0x8200040208040040208001 81 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [87] hp0Cert_p29_81 = true := by rfl

def hp0Cert_p29_87 : List (List CertTree) :=
[]

theorem checkHp0_p29_87 : checkHp0Cert (29) 0x8200040208040040208001 87 (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) [] hp0Cert_p29_87 = true := by rfl

def treeCert_p29 : List (List (List CertTree)) := [hp0Cert_p29_0,hp0Cert_p29_15,hp0Cert_p29_21,hp0Cert_p29_30,hp0Cert_p29_42,hp0Cert_p29_51,hp0Cert_p29_57,hp0Cert_p29_66,hp0Cert_p29_81,hp0Cert_p29_87]

theorem checkTree_p29 : checkForSCert (29) (inExtraK0 (29)) (inExtra (29)) (inLoss (29)) treeCert_p29 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(29 : Int))) = 0x8200040208040040208001 := by rfl
  have hA : (Nat.land 0x8200040208040040208001 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x8200040208040040208001 = [0,15,21,30,42,51,57,66,81,87] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p29
  refine checkForSCertLoop_cons checkHp0_p29_0 ?_
  refine checkForSCertLoop_cons checkHp0_p29_15 ?_
  refine checkForSCertLoop_cons checkHp0_p29_21 ?_
  refine checkForSCertLoop_cons checkHp0_p29_30 ?_
  refine checkForSCertLoop_cons checkHp0_p29_42 ?_
  refine checkForSCertLoop_cons checkHp0_p29_51 ?_
  refine checkForSCertLoop_cons checkHp0_p29_57 ?_
  refine checkForSCertLoop_cons checkHp0_p29_66 ?_
  refine checkForSCertLoop_cons checkHp0_p29_81 ?_
  refine checkForSCertLoop_cons checkHp0_p29_87 ?_
  rfl

def hp1Cert_p30_0_2 : List CertTree :=
[]

theorem checkHp1_p30_0_2 : checkKAll (30) (32) 0 2 (Nat.land 0xc12006020c940821224225 (rangeMask 0 2)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 2)) (peelOutside (32) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 2)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 2)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_2 = true := by rfl

def hp1Cert_p30_0_5 : List CertTree :=
[]

theorem checkHp1_p30_0_5 : checkKAll (30) (35) 0 5 (Nat.land 0xc12006020c940821224225 (rangeMask 0 5)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 5)) (peelOutside (35) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 5)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 5)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_5 = true := by rfl

def hp1Cert_p30_0_14 : List CertTree :=
[]

theorem checkHp1_p30_0_14 : checkKAll (30) (44) 0 14 (Nat.land 0xc12006020c940821224225 (rangeMask 0 14)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (peelOutside (44) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 14)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_14 = true := by rfl

def hp1Cert_p30_0_17 : List CertTree :=
[(P 0x82)]

theorem checkHp1_p30_0_17 : checkKAll (30) (47) 0 17 (Nat.land 0xc12006020c940821224225 (rangeMask 0 17)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 17)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 17)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_17 = true := by rfl

def hp1Cert_p30_0_29 : List CertTree :=
[(P 0x84817e7d777574716b68),(P 0x87817d777472716b)]

theorem checkHp1_p30_0_29 : checkKAll (30) (59) 0 29 (Nat.land 0xc12006020c940821224225 (rangeMask 0 29)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 29)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_29 = true := by rfl

def hp1Cert_p30_0_35 : List CertTree :=
[(P 0x77),(P 0x86837771706b68)]

theorem checkHp1_p30_0_35 : checkKAll (30) (65) 0 35 (Nat.land 0xc12006020c940821224225 (rangeMask 0 35)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 35)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_35 = true := by rfl

def hp1Cert_p30_0_42 : List CertTree :=
[(P 0x87706f6c6b),(P 0x74),(P 0x7b706f6c)]

theorem checkHp1_p30_0_42 : checkKAll (30) (72) 0 42 (Nat.land 0xc12006020c940821224225 (rangeMask 0 42)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (peelOutside (72) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 42)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_42 = true := by rfl

def hp1Cert_p30_0_44 : List CertTree :=
[(P 0x8481807d7a7770686562615c5b),(P 0x77706c68656261),(P 0x8381807a777470686562615c5b)]

theorem checkHp1_p30_0_44 : checkKAll (30) (74) 0 44 (Nat.land 0xc12006020c940821224225 (rangeMask 0 44)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 44)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 44)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_44 = true := by rfl

def hp1Cert_p30_0_47 : List CertTree :=
[(B 0x8683807d7a77746b655f5e5c 21 (P 0x69) (P 0x75)),(P 0x7d7a7774706b6a65),(P 0x807d7774706b65),(P 0x86807d787773716b655f5e5c),(B 0x83807d7a777471655f5c5b 35 (P 0x6461) (P 0x8661))]

theorem checkHp1_p30_0_47 : checkKAll (30) (77) 0 47 (Nat.land 0xc12006020c940821224225 (rangeMask 0 47)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 47)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 47)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 47)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_47 = true := by rfl

def hp1Cert_p30_0_50 : List CertTree :=
[(P 0x60),(P 0x877f7a776e6b6866),(P 0x77746b68676561),(P 0x80726f6e),(P 0x726e6b),(P 0x726e6b),(P 0x7f7873706e6b6867),(P 0x7a736e6c696867),(P 0x77746e68),(B 0x807d7a77746e6b615f5c 35 (P 0x7064) (P 0x8464))]

theorem checkHp1_p30_0_50 : checkKAll (30) (80) 0 50 (Nat.land 0xc12006020c940821224225 (rangeMask 0 50)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 50)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 50)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_50 = true := by rfl

def hp1Cert_p30_0_57 : List CertTree :=
[(B 0x77706b685d 50 (B 0x73615c 17 (P 0x66) (P 0x7d)) (P 0x877365615c)),(P 0x7473686765),(P 0x6c),(P 0x736c686765),(P 0x7b736c686761605d)]

theorem checkHp1_p30_0_57 : checkKAll (30) (87) 0 57 (Nat.land 0xc12006020c940821224225 (rangeMask 0 57)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (peelOutside (87) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 57)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_57 = true := by rfl

def hp1Cert_p30_0_65 : List CertTree :=
[(P 0x5150),(B 0x706b6858 50 (B 0x877a6e615c 17 (P 0x66) (P 0x7d)) (P 0x87615c)),(B 0x7774716b6865615c565250 47 (P 0x75) (P 0x58)),(P 0x8073706c6b676361),(P 0x6f6b66615f),(P 0x7471676564615f5c),(P 0x766f6d6765645f),(P 0x6b67),(P 0x7471676564615f5c),(P 0xa0756b67615f5c),(P 0x827a786e6b68615c),(P 0x69676361),(P 0x867b6c6b6867615d58)]

theorem checkHp1_p30_0_65 : checkKAll (30) (95) 0 65 (Nat.land 0xc12006020c940821224225 (rangeMask 0 65)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 65)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 65)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_65 = true := by rfl

def hp1Cert_p30_0_66 : List CertTree :=
[(P 0x6b666564)]

theorem checkHp1_p30_0_66 : checkKAll (30) (96) 0 66 (Nat.land 0xc12006020c940821224225 (rangeMask 0 66)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 66)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_66 = true := by rfl

def hp1Cert_p30_0_77 : List CertTree :=
[(B 0x685453504b4947 66 (P 0x514c) (B 0x584c 9 (P 0x4a) (B 0x5f 14 (P 0x4f) (B 0x63 21 D (B 0x56 44 (P 0x83676562) (P 0x876e6762)))))),(B 0x8377746e6b6865625f5c56504d4a4741403d3b38 65 (P 0x84807a713a) (B 0x3a 21 (P 0x4c4643) (B 0x93867a55 24 (B 0x46 14 (P 0x3c) (B 0 17 (P 0x3f) (B 0 29 (B 0 57 (P 0x63) (P 0x4b)) (P 0x5e)))) (P 0x7246)))),(B 0x6c6865615f5d545350 21 D (P 0x806e6756)),(P 0x7774736b686564625c5b565553504d),(B 0xa4847a746b655f5c5b59565553504d4c47 29 (P 0x4b) (P 0x635e)),(P 0x6563615f),(P 0x74706d6763625f5e5c5b56555350),(P 0x78736a6561605f5c5b56555352504d4c),(P 0x68676561),(P 0x7a68676563615f5a58),(B 0x6e685f53504d4741403d3b 21 (P 0x6665625c4c43) (B 0x4c43 44 (P 0x5a52) (B 0x8762 24 (P 0x7b7a74716b655c5b5946) (B 0x6546 17 (P 0x523f) (P 0x766f))))),(P 0x57535150)]

theorem checkHp1_p30_0_77 : checkKAll (30) (107) 0 77 (Nat.land 0xc12006020c940821224225 (rangeMask 0 77)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 77)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 77)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_77 = true := by rfl

def hp1Cert_p30_0_80 : List CertTree :=
[(P 0x60),(P 0x6b6966625c5b5a5856),(P 0x928d867d7774716e6865625f5c56504d4a4941403e3b3a38),(P 0x62),(B 0x65625f5c5655504d4c4a49 57 (P 0x938f87806f4e) (B 0x87 42 (P 0xbca67a6c58) (B 0x96818058 14 (P 0x6954) (P 0x9385)))),(B 0x6f6865625c5655504d4c4a49 14 (P 0x8074665e) (P 0x665e)),(P 0x655f5e5c),(B 0x858471676665625f5c565550 14 (P 0x7e) (P 0x5d)),(P 0x877a78aba86e625f5c504d4a49),(P 0x62),(P 0x7768625f5c5653504d4c3d3b)]

theorem checkHp1_p30_0_80 : checkKAll (30) (110) 0 80 (Nat.land 0xc12006020c940821224225 (rangeMask 0 80)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 80)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 80)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_80 = true := by rfl

def hp1Cert_p30_0_86 : List CertTree :=
[(P 0x5e),(B 0xc1544b4a474540 80 (P 0x6b69665a565552503e) (B 0x43 66 (P 0x5e5c59565552504c) (B 0x70 17 (P 0x49) (B 0x66 65 D (B 0x52 21 D (B 0x564d 51 (P 0x5b) (B 0x5b 24 (P 0x6850) (P 0x7d50)))))))),(B 0xd0ab7d776e6b685f5c5956504d4a4947413d3b38 24 (B 0x5e46 17 (P 0x3f) (P 0x6d)) (P 0x7a745e46)),(B 0xb86f6c5d54524e4a47 24 (P 0x6e6850) (P 0x9e7450)),(P 0xab807a77716b685f5c5956504d4a47),(B 0x68504a47 50 (P 0x6052) (B 0x6256c35c52 9 (P 0x7d766e6d65) (P 0x847d746e655e4f))),(P 0x9f9d837b726c635956),(P 0x655f5c5956),(P 0xb27a786e605956),(P 0x9f9d837b726c635956),(P 0xab87807a77716b685f5c5956504d4a47),(B 0x9c7d776e6b68655f5c595655504d4a494741403d3b38 24 (B 0x46 14 D (B 0 17 (P 0x3f) (B 0 21 (P 0x4c) (B 0 29 (P 0x54) (B 0 57 (P 0x4b) (P 0x67)))))) (P 0x7b46)),(B 0x5652504d4c4a3a38 17 (P 0xbbb4ac756661605b51) (B 0x61 14 (P 0x5e58554e) (B 0 47 (P 0x7d766f62) (B 0 24 (P 0x837e7c6862) (B 0xb462 42 (P 0x80a5958670) (B 0x70 29 (P 0x655b) (B 0 44 (P 0x806c) (B 0 21 (B 0x8071655b 65 (P 0x55) (P 0x6a)) (P 0xac80715b)))))))))]

theorem checkHp1_p30_0_86 : checkKAll (30) (116) 0 86 (Nat.land 0xc12006020c940821224225 (rangeMask 0 86)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 86)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 86)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_86 = true := by rfl

def hp1Cert_p30_0_87 : List CertTree :=
[(B 0x685a55504e4b4947423f 9 (P 0x40) (B 0x584a 77 (P 0x8441) (B 0x5641 80 (P 0x3e) (P 0x87)))),(B 0x635d58565551504a494746 24 (P 0x67654f) (P 0x746c654f)),(P 0x67655e5d56555150),(P 0x655e585655),(P 0x5d),(P 0x5e5d),(B 0x6b5e5d585551504e 24 (P 0x67654f) (P 0x6c654f)),(B 0x5f585551504e49474642 24 (P 0x59) (P 0x8465)),(P 0x5d),(B 0x4e4a47423f3b 2 (P 0x5739) (B 0 17 (P 0x665d5848) (B 0x49 9 (P 0x675e5d5840) (B 0x5956 66 D (B 0x51 24 (P 0x7c76746850) (B 0x50 47 (P 0x655f5e5d4f) (P 0x65b3b283)))))))]

theorem checkHp1_p30_0_87 : checkKAll (30) (117) 0 87 (Nat.land 0xc12006020c940821224225 (rangeMask 0 87)) (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (peelOutside (117) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 87)) (30))))) (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) hp1Cert_p30_0_87 = true := by rfl

def hp0Cert_p30_0 : List (List CertTree) := [hp1Cert_p30_0_2,hp1Cert_p30_0_5,hp1Cert_p30_0_14,hp1Cert_p30_0_17,hp1Cert_p30_0_29,hp1Cert_p30_0_35,hp1Cert_p30_0_42,hp1Cert_p30_0_44,hp1Cert_p30_0_47,hp1Cert_p30_0_50,hp1Cert_p30_0_57,hp1Cert_p30_0_65,hp1Cert_p30_0_66,hp1Cert_p30_0_77,hp1Cert_p30_0_80,hp1Cert_p30_0_86,hp1Cert_p30_0_87]

theorem checkHp0_p30_0 : checkHp0Cert (30) 0xc12006020c940821224225 0 (inExtraK0 (30)) (inExtra (30)) (inLoss (30)) [2,5,9,14,17,21,24,29,35,42,44,47,50,51,57,65,66,77,80,86,87] hp0Cert_p30_0 = true := by
  unfold hp0Cert_p30_0
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_2 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_5 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_14 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_17 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_42 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_47 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_50 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_77 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p30_0_87 ?_
  rfl

end Gk04
