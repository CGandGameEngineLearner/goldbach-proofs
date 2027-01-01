import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_p42_2_9 : List CertTree :=
[(K 0x8b8a89878582)]

theorem checkHp1_p42_2_9 : checkKAll (42) (53) 2 9 (Nat.land 0x24020044108961028224 (rangeMask 2 9)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 9)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_9 = true := by rfl

def hp1Cert_p42_2_15 : List CertTree :=
[(P 0x7d7b7876)]

theorem checkHp1_p42_2_15 : checkKAll (42) (59) 2 15 (Nat.land 0x24020044108961028224 (rangeMask 2 15)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 15)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_15 = true := by rfl

def hp1Cert_p42_2_17 : List CertTree :=
[(B 0x88867f7d 9 (P 0x89) D),(K 0x8c898685827e)]

theorem checkHp1_p42_2_17 : checkKAll (42) (61) 2 17 (Nat.land 0x24020044108961028224 (rangeMask 2 17)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (peelOutside (61) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 17)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_17 = true := by rfl

def hp1Cert_p42_2_24 : List CertTree :=
[(B 0 15 (P 0x8782787573) (P 0x82a9a18b8987847f75)),(P 0x8c8582817d7b7a),(B 0x9d8784837e 9 D (P 0x8281)),(P 0x8c89888582817f7d7b)]

theorem checkHp1_p42_2_24 : checkKAll (42) (68) 2 24 (Nat.land 0x24020044108961028224 (rangeMask 2 24)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 24)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_24 = true := by rfl

def hp1Cert_p42_2_29 : List CertTree :=
[(B 0x837a7573 15 (P 0x77) (P 0x887f7c)),(P 0x8c8a897e7c7a73),(P 0x807b7a7372)]

theorem checkHp1_p42_2_29 : checkKAll (42) (73) 2 29 (Nat.land 0x24020044108961028224 (rangeMask 2 29)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (peelOutside (73) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 29)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_29 = true := by rfl

def hp1Cert_p42_2_30 : List CertTree :=
[(B 0x787570 9 (P 0x7a73) (B 0x73 17 D (B 0x7e 24 (P 0x8281) (P 0x88858172)))),(P 0x7a787675),(P 0x8885847e787675)]

theorem checkHp1_p42_2_30 : checkKAll (42) (74) 2 30 (Nat.land 0x24020044108961028224 (rangeMask 2 30)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 30)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_30 = true := by rfl

def hp1Cert_p42_2_32 : List CertTree :=
[(P 0x88a09d9b8c77726e6d6a),(P 0x7b),(B 0x9c8c896e 15 (P 0x7b777673) (B 0x7e7c7b7a77 5 D (B 0 17 D (K 0)))),(B 0xb287726e6d 15 (P 0x807e7c75) (P 0x88807f7c77)),(P 0x86786e)]

theorem checkHp1_p42_2_32 : checkKAll (42) (76) 2 32 (Nat.land 0x24020044108961028224 (rangeMask 2 32)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 32)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_32 = true := by rfl

def hp1Cert_p42_2_35 : List CertTree :=
[(B 0x74 30 (P 0x7869) (B 0x75706c 17 (P 0x827d) (P 0x85827d73))),(B 0x74706c 5 (P 0x6e) (B 0 24 (P 0x89817a6f) (B 0x8c7e7a6f 15 (P 0x71) (B 0 17 (X 0x73 (LeafCert.inLossNotExtra [14] [(47,[(-3,-1)])] [47] [[(14,1),(21,1),(29,1),(32,1),(39,1),(47,2),(65,1)]])) (K 0x7673))))),(P 0x7a7470),(B 0x87747063 15 (P 0x7768) (B 0x8d8a837c 5 (P 0x6d) (B 0x76b18b887f6764 17 D (P 0x6a)))),(B 0x74706e 9 (P 0x7a6b) (B 0x7d 24 (P 0x7e7a726f) (B 0x726f 15 (P 0x8071) D)))]

theorem checkHp1_p42_2_35 : checkKAll (42) (79) 2 35 (Nat.land 0x24020044108961028224 (rangeMask 2 35)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 35)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_35 = true := by rfl

def hp1Cert_p42_2_39 : List CertTree :=
[(B 0x63 35 (P 0xa98475747061) (B 0 30 (B 0x78 9 (P 0x897a7572) (B 0 29 (P 0x978776) (B 0x76 17 (B 0xaaa77e 15 D (B 0 24 (P 0x7b) D)) (P 0x8b7e)))) (B 0x706d66 32 (P 0xa097948c726e) (B 0 9 (P 0x8b7a7573726b64) (B 0x8c64 29 (P 0x7c76757367) (B 0 15 (P 0x7f7c75736a) (B 0xa67f75 24 (P 0x9b978b84) D))))))),(P 0x7d7a716f6b),(B 0x878375706f 9 (P 0x777371) (P 0x7b77)),(P 0x8b858482817e7572706f),(P 0x8b8482817e7572706f),(P 0x817c7872706f6d),(B 0x78756f 29 (P 0x7e766d) (P 0x8b85847e76)),(B 0x6f6e 15 (P 0x9b8c87837c737170) (B 0x76a989847c706a 24 (P 0x81) D)),(P 0x898474726b)]

theorem checkHp1_p42_2_39 : checkKAll (42) (83) 2 39 (Nat.land 0x24020044108961028224 (rangeMask 2 39)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 39)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_39 = true := by rfl

def hp1Cert_p42_2_50 : List CertTree :=
[(B 0x66615e5d5b 15 (P 0xbab78768) (B 0 17 (P 0x8b75b2b07d6e6d) (B 0 30 (P 0x787769) (B 0 39 (P 0x7d726f6d6c6a6360) (B 0x87756c 29 (P 0x706d) (B 0x8b6d 32 (P 0x736e6a) (P 0x8885b89f9e89826a))))))),(B 0x6c6563615f5e5d 39 (P 0x60) (B 0x89 32 (P 0x67) (B 0x8d88826e67 17 (B 0x7e 15 (P 0x62) (B 0 24 (B 0 29 (P 0x6a) (B 0 30 (P 0x69) (B 0 35 (X 0 (LeafCert.inLossNotExtra [14] [(47,[(4,-1)])] [47] [[(14,1),(21,1),(47,2),(54,1),(80,1)]])) (P 0x64)))) (P 0x6f))) (P 0x7e7d)))),(P 0x87716f),(B 0x7d726e6c65 24 (P 0x6b) D),(B 0x8c807a726f 17 D (K 0)),(P 0x706e6d6c),(P 0x746f),(B 0x7c766f 24 (B 0x8c726e 30 (P 0x746c) (B 0x6c 17 D (B 0 29 D (K 0)))) D),(B 0x7d726e6c65 24 (P 0x6b) D),(B 0x7d756f64 15 (P 0x7165) (B 0x65 24 D D))]

theorem checkHp1_p42_2_50 : checkKAll (42) (94) 2 50 (Nat.land 0x24020044108961028224 (rangeMask 2 50)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (peelOutside (94) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 50)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_50 = true := by rfl

def hp1Cert_p42_2_54 : List CertTree :=
[(B 0x635e5754 50 (P 0x6765615c52) (B 0 9 (P 0x8985736d6c676664615f5d5c55) (B 0x5855 15 (P 0x61c18a87716d6865) (B 0x5b 24 (B 0x8172 30 (P 0x807e7a787766) (P 0x8887a09d9c89847566)) D)))),(B 0x73716c6b6662605f5e5d5c58 24 D (P 0x8c)),(B 0xa587716865605e 30 D (P 0x988a7f75)),(B 0x8663605e 24 (P 0xa08b8984817a72) D),(P 0x8988807e7c7a6e),(B 0xb286767470 24 (P 0x7c6c) D),(P 0x74),(B 0x7d63605e 24 (P 0x8b8280a287a098898172) D),(B 0x66605e5d5c 15 (P 0x876865) (P 0x98897ab86561))]

theorem checkHp1_p42_2_54 : checkKAll (42) (98) 2 54 (Nat.land 0x24020044108961028224 (rangeMask 2 54)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 54)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_54 = true := by rfl

def hp1Cert_p42_2_65 : List CertTree :=
[(B 0x5e5d5756524f4e4c 30 (P 0xa5867b786c69) (B 0x6c 29 (P 0x7f7e736f6d6b615b) (B 0xc16d61 54 (P 0x7a736b636051) (B 0x66 15 (P 0x656253) (B 0 39 (B 0x756f60 50 (P 0x6e6a) (P 0x7d7a6a)) (B 0x75 17 (B 0x826f 50 (P 0x675f) (P 0x6764)) (B 0x82 32 (P 0x7c) (B 0xa98b 50 (P 0x6a5855) (B 0x5855 24 (P 0x5c) (B 0x6e 9 (B 0x5f4d 35 D (K 0)) D)))))))))),(B 0x6c5f5e5d5b565452504f4e 54 (P 0x7a716a636251) (B 0x6358 39 (P 0x60) (B 0x897a 29 (P 0x736f6a61) (B 0x6a 15 (P 0x6553) (B 0 30 (P 0x746f62) (B 0 24 (B 0x816f 32 (B 0x8d 17 (P 0x7e) (B 0 35 (B 0x6b67 50 (P 0x55) (X 0 LeafCert.inExtraK0)) (B 0x6b67 50 (X 0 LeafCert.inExtraK0) (P 0x55)))) (P 0x6e)) (B 0x7e6f 32 D (B 0 50 (P 0x6e5c) (B 0x5c 35 D (B 0 17 (K 0x6755) (K 0x6755))))))))))),(P 0x876f6b68625e5d5b),(B 0x826c635f5e5d5b5856 24 (P 0x6f6e6b6a5c) D),(B 0x6b 30 (P 0x7774716e6c65) (B 0x716c 29 (P 0x6f64) (B 0 39 (B 0x806f6e 17 (B 0 32 D (B 0 35 D (K 0))) (P 0x7a)) (B 0x726f 17 D (B 0x6e 35 (P 0x7d) (B 0x89 32 (K 0x6a67) (K 0x6a67))))))),(B 0x826c635f5e5d5b5856 24 (P 0x6f6e6b6a5c) D),(B 0x7ea287716b66605e5d5b55 35 (B 0x7573 24 (B 0x9b8c 15 (P 0x56) (B 0 17 D (B 0 29 (P 0x64) (B 0 30 (P 0x65) (B 0 32 (B 0 39 D (B 0 50 D (K 0))) (P 0x67)))))) (P 0x5f)) (P 0x8975))]

theorem checkHp1_p42_2_65 : checkKAll (42) (109) 2 65 (Nat.land 0x24020044108961028224 (rangeMask 2 65)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 65)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_65 = true := by rfl

def hp1Cert_p42_2_74 : List CertTree :=
[(B 0x68544f4c454440 15 (P 0x5cc7bcbbad8777624e4d47) (B 0x8777 9 (B 0x716f64615655504e41 17 (P 0x6d5e) (P 0x896d5e)) (B 0 24 (P 0x6f6562615f565150) D))),(B 0x716f6864615d 17 (P 0x7e6d) (B 0x5e 54 (B 0x63 39 D (B 0x8c72 29 (P 0x6a) (P 0x7c))) (P 0x7e63))),(B 0x7c77716f6b63625e5c 24 (P 0x5f) (P 0x8473)),(B 0xbead86776d686258544f4d4c 24 (P 0x6564615f50) D),(P 0x6f68),(B 0x776863625e58544f 24 (P 0x50) D),(B 0x716f6862615d5b5554 29 (P 0x6a) (P 0x7c73))]

theorem checkHp1_p42_2_74 : checkKAll (42) (118) 2 74 (Nat.land 0x24020044108961028224 (rangeMask 2 74)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 74)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_74 = true := by rfl

def hp1Cert_p42_2_77 : List CertTree :=
[(B 0x574f4c4a453d3c 15 (B 0xbcad877768534e4744 9 (P 0x4d) (P 0x56)) (B 0 54 (B 0x81d3c4aa7ddb63514e 30 (P 0x5d53) (P 0xb1a2847566)) (B 0x4e 65 (B 0x635d5b53524341 17 (P 0x856e5fc758) (P 0x88756c6a62615e5855)) (B 0x5b 9 (B 0x8c6662615e5d53524d46413e 29 (P 0x7e7c) (P 0x8273ab7c6d)) (B 0x41 24 (P 0x756d6c6b6a62615f5e5d5c5352504d) D))))),(B 0x544e4a45 65 (P 0x6e6c6763) (B 0x6c5d5b534d46 5 (P 0x44) (B 0x634f4c 24 (B 0x8c50 39 (P 0x8174) (P 0x5f)) (P 0xad8c6550)))),(B 0xbdad8768635b54 24 (P 0x655c) (P 0x7e77745e5c)),(B 0x5b544a 24 (P 0x6c6564625f5c504e4d) D),(B 0x716c 5 (P 0x9e9889706762) (P 0x7262)),(B 0x4e4a46454341 5 (P 0x7c75726a6867635e5d5b) (B 0x5d555352 15 (P 0x685c563e) (B 0x62 24 (B 0x6c5f47 30 (P 0x716b65) (P 0x7c747165)) D))),(B 0x68544c4a45403d3c 9 (P 0x504e4d3e) (B 0x41 15 (B 0xcdab7c776f6356534e44 24 (P 0x7b5c) (P 0x7e745c)) (B 0x77 24 (B 0xcdca8c62615f5c534e4d 17 (P 0x826d5e) (P 0x81806d5e)) D)))]

theorem checkHp1_p42_2_77 : checkKAll (42) (121) 2 77 (Nat.land 0x24020044108961028224 (rangeMask 2 77)) (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 2) (Nat.shiftLeft 1 77)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_2_77 = true := by rfl

def hp0Cert_p42_2 : List (List CertTree) := [hp1Cert_p42_2_9,hp1Cert_p42_2_15,hp1Cert_p42_2_17,hp1Cert_p42_2_24,hp1Cert_p42_2_29,hp1Cert_p42_2_30,hp1Cert_p42_2_32,hp1Cert_p42_2_35,hp1Cert_p42_2_39,hp1Cert_p42_2_50,hp1Cert_p42_2_54,hp1Cert_p42_2_65,hp1Cert_p42_2_74,hp1Cert_p42_2_77]

theorem checkHp0_p42_2 : checkHp0Cert (42) 0x24020044108961028224 2 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [5,9,15,17,24,29,30,32,35,39,44,50,54,65,74,77] hp0Cert_p42_2 = true := by
  unfold hp0Cert_p42_2
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_39 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_2_77 ?_
  rfl

def hp1Cert_p42_5_9 : List CertTree :=
[]

theorem checkHp1_p42_5_9 : checkKAll (42) (56) 5 9 (Nat.land 0x24020044108961028224 (rangeMask 5 9)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_9 = true := by rfl

def hp1Cert_p42_5_15 : List CertTree :=
[]

theorem checkHp1_p42_5_15 : checkKAll (42) (62) 5 15 (Nat.land 0x24020044108961028224 (rangeMask 5 15)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (peelOutside (62) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 15)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_15 = true := by rfl

def hp1Cert_p42_5_17 : List CertTree :=
[]

theorem checkHp1_p42_5_17 : checkKAll (42) (64) 5 17 (Nat.land 0x24020044108961028224 (rangeMask 5 17)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 17)) (peelOutside (64) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 17)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_17 = true := by rfl

def hp1Cert_p42_5_24 : List CertTree :=
[(B 0x9b928c89807a 15 (P 0x7c7b) (P 0x847b)),(P 0x858481807f7e7c),(P 0x898885817f7e7d7c7b)]

theorem checkHp1_p42_5_24 : checkKAll (42) (71) 5 24 (Nat.land 0x24020044108961028224 (rangeMask 5 24)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (peelOutside (71) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 24)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_24 = true := by rfl

def hp1Cert_p42_5_29 : List CertTree :=
[(B 0x85a09b8c837a 15 (P 0x80) (B 0 17 (P 0x86) (B 0 24 (P 0x7b) (K 0)))),(P 0x898683807f7c7a77767572),(P 0x8583817f7a7675)]

theorem checkHp1_p42_5_29 : checkKAll (42) (76) 5 29 (Nat.land 0x24020044108961028224 (rangeMask 5 29)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 29)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_29 = true := by rfl

def hp1Cert_p42_5_30 : List CertTree :=
[(P 0x898685847f7c7b7876),(B 0x7e7c 17 (P 0x8d82) (P 0x8281)),(B 0x9687836f6d69 15 (P 0x8d807f7c70) (B 0x807f7c7570 9 D (B 0 24 (P 0x7b) D)))]

theorem checkHp1_p42_5_30 : checkKAll (42) (77) 5 30 (Nat.land 0x24020044108961028224 (rangeMask 5 30)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 30)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_30 = true := by rfl

def hp1Cert_p42_5_32 : List CertTree :=
[(P 0x81),(P 0x81),(P 0x7a777572),(B 0x8783756e6d 17 D (B 0x8b8a73 15 (P 0x7877) (B 0x7f7c77 9 (P 0x6b) (B 0 24 (P 0x6f) D))))]

theorem checkHp1_p42_5_32 : checkKAll (42) (79) 5 32 (Nat.land 0x24020044108961028224 (rangeMask 5 32)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (peelOutside (79) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 32)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_32 = true := by rfl

def hp1Cert_p42_5_35 : List CertTree :=
[(B 0x8c746f 17 D (B 0x88827d73 30 (P 0x6c) (B 0x8b70 24 (B 0x72 15 (P 0x7b) (B 0 29 (P 0x6d) (X 0 LeafCert.inExtraK0))) (P 0x8172)))),(B 0x8b8a87807c7775727170 24 (P 0x6c) (B 0x74 17 (P 0x6d) (X 0 LeafCert.inExtraK0))),(P 0x7a767574),(B 0x8c8b87837574706d67666160 17 (P 0x886a64) (B 0xa0888264 24 (P 0x63) (B 0x6b 15 (P 0x62) D))),(B 0x97968c87786f 15 (P 0x84807b75706b) (P 0x84807d7b7675706b)),(B 0x8c7d6e 30 (P 0x6966) (B 0x7066 29 D (B 0xb58a7c726a 17 (P 0x6d) (P 0x8277766d))))]

theorem checkHp1_p42_5_35 : checkKAll (42) (82) 5 35 (Nat.land 0x24020044108961028224 (rangeMask 5 35)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (peelOutside (82) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 35)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_35 = true := by rfl

def hp1Cert_p42_5_39 : List CertTree :=
[(P 0x7a),(P 0x867f),(B 0x7d7572 24 (P 0x8b85817b) (B 0x817b6f 15 (P 0x82807c) (P 0x84827c))),(B 0xa09e8b8481757270 9 D (P 0x7a)),(P 0x8a7f),(B 0x8c7c77726e6d 30 (P 0x78) (B 0x75 15 (P 0x71) (P 0x8984))),(P 0x84)]

theorem checkHp1_p42_5_39 : checkKAll (42) (86) 5 39 (Nat.land 0x24020044108961028224 (rangeMask 5 39)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 39)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 39)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_39 = true := by rfl

def hp1Cert_p42_5_44 : List CertTree :=
[(B 0x66 39 (P 0x6c63) (B 0x6f 15 (P 0x8a72716d68) (B 0 17 (P 0x8681726d) (B 0 35 (P 0x9b8c8a837d74) (B 0xacab9b8c83746b67 24 (P 0x7b) (B 0 30 D (B 0 32 (P 0x73) (B 0 29 (K 0x76) (K 0x76))))))))),(B 0x8a83746d6a6865 24 (P 0x6c6b) (P 0x8985846b)),(B 0x86858172706d6b 24 (P 0x6e) D),(P 0x6c),(B 0x8a878583757470 24 (P 0x7a716b) D),(B 0xab9c978683787775746f69 24 (P 0x7a) D),(B 0x9d9a8c8b868172706d6b 24 (P 0x6e) D),(B 0x6f 29 (P 0xa6a085837f7574706b) (B 0x83 32 (P 0x7c766e6a67) (B 0x9885b5b27c 17 (P 0x64) (B 0x928b7d6d 24 (P 0x6c) (B 0x8976 15 (B 0x62 30 (P 0x66) (X 0 LeafCert.inExtraK0)) D))))),(P 0x837d726d6b66636261)]

theorem checkHp1_p42_5_44 : checkKAll (42) (91) 5 44 (Nat.land 0x24020044108961028224 (rangeMask 5 44)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 44)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_44 = true := by rfl

def hp1Cert_p42_5_50 : List CertTree :=
[(B 0x66656160 17 (P 0xaf8c7d6f6e6a) (B 0x6f64 39 (P 0x6c6a63) (B 0x89 35 (P 0x706e) (B 0x9b8c7d 15 (P 0x988b68) (B 0x8b 29 (P 0x836d67) (B 0x6d 24 (P 0x7472) (B 0 30 (P 0x6c67) (B 0 32 (B 0x827c77 44 D (X 0 LeafCert.inExtraK0)) (B 0x736a 44 (K 0x67) (K 0x67)))))))))),(B 0x686260 17 (P 0x5e) (B 0 32 (P 0x8a8177726e6d64) (B 0x8a7d736e6d64 24 (P 0x8165) (B 0x65 30 (B 0x807a66 35 (B 0x706b 29 (P 0x6a) (B 0 39 (P 0x5d) (X 0 LeafCert.inExtraK0))) (P 0x846b61)) (P 0x8988847a66))))),(B 0x86726057 24 (P 0x7a7565635c) D),(P 0x8a888482817d757473726f6e6360),(B 0xb88c8b89817d776f60 24 (P 0x746b5c) D),(B 0x89847d6f60 24 (P 0x8a817e74726e65635c) D),(P 0x7d75),(B 0x7d6e66656160 39 (P 0x726f6c6a63) (B 0x6f 15 (P 0x716b6a62) (B 0 24 (P 0x7a75746b) D)))]

theorem checkHp1_p42_5_50 : checkKAll (42) (97) 5 50 (Nat.land 0x24020044108961028224 (rangeMask 5 50)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 50)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_50 = true := by rfl

def hp1Cert_p42_5_54 : List CertTree :=
[(P 0x8576736f6d),(B 0x6663625e 9 (P 0x6e6d6b5f) (P 0x817f7c75706d6b6561)),(B 0x817c726d66635e 9 (P 0x6561) (B 0x61 15 (P 0x847fab877d74) (B 0 24 (B 0 35 (P 0x7064) (P 0x6b64)) D))),(P 0x6c),(B 0x836d666361 32 (P 0x7c7b6e6c) (B 0x7c67 9 (B 0x8475 15 (P 0x8782) (B 0 29 (P 0x78) (B 0 30 (P 0x69) (B 0 24 (B 0 35 (P 0x64) (P 0x736f)) (B 0 35 (X 0x7e6f LeafCert.inExtraK0) (P 0x64)))))) (B 0 24 (B 0x8475 35 (P 0x89827e6f) (P 0x6b64)) (B 0xa7a6857a 15 (P 0x8782) D)))),(B 0x6663625e 9 (P 0x6e6d6b5f) (B 0x87866d6b61 24 (P 0x6e) D)),(P 0x6e6d)]

theorem checkHp1_p42_5_54 : checkKAll (42) (101) 5 54 (Nat.land 0x24020044108961028224 (rangeMask 5 54)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 54)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_54 = true := by rfl

def hp1Cert_p42_5_65 : List CertTree :=
[(B 0x5f5b57565251 54 (P 0x8c7a6f6d666461605d5854) (B 0x6660 39 (P 0x6c63) (B 0x6f 17 (P 0x97968c72645e58) (B 0x55 15 (P 0x6b6564625e5c5853) (B 0 30 (P 0x7e7a726d6c65) (B 0 24 (P 0xa29c9b89847b72) (B 0x8c8172 44 (P 0x74655e) (B 0x5e 35 (P 0x74716458) (B 0 29 (B 0x88837a7170 32 (P 0x6d) (B 0 50 D (K 0))) (B 0x7a71 32 (B 0x7c6d64 50 (X 0x58 LeafCert.inExtraK0) (P 0x6a58)) (B 0x64 50 (K 0x6a6158) (X 0x6158 (LeafCert.neither [17,26] [] [17,26] [[(17,1),(21,1),(35,1),(39,1),(77,1),(95,1)],[(26,1),(30,1),(86,1)]] 0x804020000000008844220000 1 []))))))))))))),(B 0x665f5756514c48 24 (B 0x6f6e6b6564634d 35 (P 0x756a) (P 0xa79889)) D),(B 0xaaa18165605f575651 39 (P 0x54) (P 0x635c)),(B 0x66605f575651 24 (P 0xc0aead89aaa7a18481654d) D),(P 0x7a6f6d6b)]

theorem checkHp1_p42_5_65 : checkKAll (42) (112) 5 65 (Nat.land 0x24020044108961028224 (rangeMask 5 65)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 65)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_65 = true := by rfl

def hp1Cert_p42_5_74 : List CertTree :=
[(B 0xbd816860585751504f 17 (P 0x6d676655) (B 0x7c726d 15 (P 0x53) (B 0x71 24 (P 0x5c) (B 0 39 (P 0x6c) (B 0x89 30 D (B 0 35 (P 0x74) (B 0 54 (P 0x5d) (B 0 29 (B 0x7a 50 D (B 0 44 (B 0x67 65 D (K 0)) (B 0x67 65 (K 0x52) (K 0x52)))) (B 0x7a 44 (B 0x67 65 D (B 0 50 (K 0x61) (K 0x61))) (B 0x67 50 (B 0x61 65 (K 0x52) (K 0x52)) (B 0x61 65 (K 0x52) (K 0x52)))))))))))),(B 0x7c775b5756514f4c494847 54 (P 0x9b988c8a75666261605c4e) (B 0x87968a60 17 (P 0x46) (B 0 24 (P 0x4d) (B 0 39 (P 0x5d) (B 0 30 (B 0x807a756653 50 (B 0x5c 35 (B 0x85 29 (P 0x52) (B 0 44 D (X 0 LeafCert.inExtraK0))) (P 0x6b)) (P 0x895c)) (B 0x756653 35 (B 0x6b 29 D (B 0x7170 50 (P 0x52) (B 0 44 (X 0x6158 LeafCert.inExtraK0) (X 0x6158 LeafCert.inExtraK0)))) (P 0x89766b))))))),(B 0x86776857524d4c48463f 24 (B 0x816e655f565044 29 (P 0x9f8a7c) (P 0xada97c)) D),(P 0xb9b7b0afaaa1816e68605f5b575651504d4c48),(B 0x68574c4843403f 54 (P 0x737166646261605d45) (B 0x6651 39 (P 0x837c7675726c6054) (B 0x7260 15 (P 0x6b5c533b) (B 0x8a56 24 (P 0x7b746e6b65635f44) D))))]

theorem checkHp1_p42_5_74 : checkKAll (42) (121) 5 74 (Nat.land 0x24020044108961028224 (rangeMask 5 74)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 74)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_74 = true := by rfl

def hp1Cert_p42_5_77 : List CertTree :=
[(B 0xb79b8c665752514f4c4a4846 15 (P 0x686747) (P 0x726b6753)),(P 0x817775726867665e585756),(B 0x66574f4c4a4948 24 (P 0x756b6a6261605f5e4d) D),(B 0x626160 30 (P 0xa77765) (P 0x757165)),(B 0x665e574f4c4a4948 24 (P 0x756f6b6a6261605f4d) D),(B 0x68574f4a48403f 9 (P 0x504d3e) (B 0x41 15 (P 0x817c77757267665e5b5653525144) (B 0x77 24 (B 0x62615f5c5352514d 17 (B 0x5e 50 D (B 0x67 44 D (P 0x6d))) (P 0x815e)) D)))]

theorem checkHp1_p42_5_77 : checkKAll (42) (124) 5 77 (Nat.land 0x24020044108961028224 (rangeMask 5 77)) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 77)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_5_77 = true := by rfl

def hp0Cert_p42_5 : List (List CertTree) := [hp1Cert_p42_5_9,hp1Cert_p42_5_15,hp1Cert_p42_5_17,hp1Cert_p42_5_24,hp1Cert_p42_5_29,hp1Cert_p42_5_30,hp1Cert_p42_5_32,hp1Cert_p42_5_35,hp1Cert_p42_5_39,hp1Cert_p42_5_44,hp1Cert_p42_5_50,hp1Cert_p42_5_54,hp1Cert_p42_5_65,hp1Cert_p42_5_74,hp1Cert_p42_5_77]

theorem checkHp0_p42_5 : checkHp0Cert (42) 0x24020044108961028224 5 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [9,15,17,24,29,30,32,35,39,44,50,54,65,74,77] hp0Cert_p42_5 = true := by
  unfold hp0Cert_p42_5
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_9 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_15 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_5_77 ?_
  rfl

def hp1Cert_p42_9_17 : List CertTree :=
[]

theorem checkHp1_p42_9_17 : checkKAll (42) (68) 9 17 (Nat.land 0x24020044108961028224 (rangeMask 9 17)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 17)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_17 = true := by rfl

def hp1Cert_p42_9_24 : List CertTree :=
[(P 0x8c858481807f7e)]

theorem checkHp1_p42_9_24 : checkKAll (42) (75) 9 24 (Nat.land 0x24020044108961028224 (rangeMask 9 24)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (peelOutside (75) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 24)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_24 = true := by rfl

def hp1Cert_p42_9_29 : List CertTree :=
[(B 0x8483807f7d 17 (P 0x82) (P 0x86)),(P 0x8a8984817b7a)]

theorem checkHp1_p42_9_29 : checkKAll (42) (80) 9 29 (Nat.land 0x24020044108961028224 (rangeMask 9 29)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (peelOutside (80) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 29)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_29 = true := by rfl

def hp1Cert_p42_9_32 : List CertTree :=
[(P 0x8786807d7571706e6b),(B 0x9e8d8a878381807f7d7a77716e6b67645f 15 (P 0x7570) (P 0x6a61))]

theorem checkHp1_p42_9_32 : checkKAll (42) (83) 9 32 (Nat.land 0x24020044108961028224 (rangeMask 9 32)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 32)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_32 = true := by rfl

def hp1Cert_p42_9_35 : List CertTree :=
[(P 0x7877757471706b67656462),(B 0x827b74 24 (P 0x8985817e7a) (B 0x857e7a76 15 D (X 0 (LeafCert.inLossNotExtra [21] [(47,[(4,-1)])] [47] [[(21,1),(29,1),(39,1),(47,2),(65,1)]])))),(P 0x8582817e7d7a),(P 0x81807f7c787471706b676462),(P 0x75),(B 0x81807d7a74716e6b 15 (P 0x8a87867c70) (B 0x8470 29 (P 0x83) (B 0 30 (P 0x8778) (P 0x9a8a))))]

theorem checkHp1_p42_9_35 : checkKAll (42) (86) 9 35 (Nat.land 0x24020044108961028224 (rangeMask 9 35)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 35)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_35 = true := by rfl

def hp1Cert_p42_9_44 : List CertTree :=
[(B 0xa6a08771 35 (P 0x7d74) (B 0x74 32 (P 0x88) (P 0x77))),(B 0x837da8867b726d 24 (P 0x8c89847a) (P 0x8d897a)),(P 0x89807c7a7674736f6d6b),(K 0x837c7a7674736f6d6b),(P 0x777473),(P 0x817c7a7772716b),(B 0xb1847d7c746d65 24 (P 0x96918d8c897f7e) (B 0x8d8c7f7e 29 (P 0x7671) (B 0x71 30 D (B 0 32 D (K 0))))),(P 0x756c)]

theorem checkHp1_p42_9_44 : checkKAll (42) (95) 9 44 (Nat.land 0x24020044108961028224 (rangeMask 9 44)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 44)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_44 = true := by rfl

def hp1Cert_p42_9_50 : List CertTree :=
[(B 0x7d716e6b6865625f5c585655 32 (B 0x7667615e 39 (P 0x7570) (P 0x837c70)) (P 0xbba18d8c8a8987838077)),(B 0x6c65 39 (P 0x6f67) (B 0x897b726d67 15 (P 0x6a) (B 0 29 D (B 0 30 (P 0x70) (B 0 32 (B 0x806e 24 (B 0x887e7a 35 (P 0x73) (P 0x6b)) (B 0x7e 35 (X 0x766b LeafCert.inExtraK0) (X 0x766b LeafCert.inExtraK0))) (P 0x8d88806e)))))),(P 0xa68d8c7e7d6f66655f5c),(B 0x817b 24 (P 0x7d76) (B 0xa09c928d76 30 (P 0x8782) (B 0x82 15 D (B 0 29 (P 0x70) (X 0 LeafCert.inExtraK0))))),(B 0xa69f8d8c7e6f66655c 32 (B 0x73 30 (P 0x80) (B 0xa582 15 D (B 0 29 (P 0x70) (X 0 LeafCert.inExtraK0)))) (P 0x6e)),(P 0x726f),(B 0x65625f5c5855 32 (P 0x9b988d8a898783807d7c77716e6b) (B 0x6e615e 30 (B 0x89b1acab867d7c78776d 29 D (P 0x69)) (B 0 17 (P 0xb8b2aa9f998d867b6d6c5d) (B 0x8d6ab8a49a87867d6d 29 (P 0x70) (B 0xa08b 24 (P 0x7a) (B 0 35 (P 0x74) (B 0 39 (P 0x70) (K 0))))))))]

theorem checkHp1_p42_9_50 : checkKAll (42) (101) 9 50 (Nat.land 0x24020044108961028224 (rangeMask 9 50)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 50)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_50 = true := by rfl

def hp1Cert_p42_9_54 : List CertTree :=
[(B 0x7573 35 (P 0x84) (P 0x7d))]

theorem checkHp1_p42_9_54 : checkKAll (42) (105) 9 54 (Nat.land 0x24020044108961028224 (rangeMask 9 54)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 54)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_54 = true := by rfl

def hp1Cert_p42_9_65 : List CertTree :=
[(B 0x8c8a807d6eb7867a716b68625f5c565553504d4c 32 (P 0x76615a) (B 0xbb7b 44 (B 0x70 17 (P 0x5d) (B 0 24 D (B 0 50 D (P 0x64)))) (P 0x8770))),(B 0x6c655f5e5d5b56 54 (P 0x7a7572716058) (B 0x7b726358 39 (P 0x6f) (B 0x7a 29 (P 0x73) (B 0 30 (P 0x8a7e7877) (B 0 44 (P 0x747062) (B 0x62 35 (B 0x8067 24 (B 0x7e6b 32 (B 0 50 (P 0x5c) (X 0 LeafCert.inExtraK0)) (P 0x6e)) (P 0x6b)) (B 0x67 24 (B 0x948c7e6b 32 (B 0 50 (X 0 LeafCert.inExtraK0) (P 0x5c)) (P 0x6e)) (B 0x8d7e 32 (B 0x80 50 (X 0x5c LeafCert.inExtraK0) (P 0x6e5c)) (B 0x80 50 (P 0x6e5c) (K 0x5c)))))))))),(B 0x9889655f5c5b5655 29 (P 0x7873716157) (B 0 44 (P 0xa19e978c87837f6d) (B 0 30 (P 0x7471706a666258) (B 0x716258 32 (P 0x82807b736d6c5a) (B 0x7b6e 35 (B 0x887f7d 39 (P 0x8d8073) (P 0x6f)) (B 0x8c8576 39 (P 0x706f) (P 0x7e7473))))))),(B 0x998a877e78716f 24 D (B 0 30 D (B 0 32 (P 0x6d) (B 0 35 (P 0x88) (B 0 39 (P 0x70) (B 0 44 D (K 0))))))),(P 0x787774706665625f5b),(B 0xb7b27b72716d6c 30 D (B 0x9c8b8a 24 (P 0x736e) (P 0x8d6e))),(P 0x7d7a74716f6e),(P 0x7d7a74716f6e),(P 0x9e8786837f7a7874706665625f5b),(B 0x9889655f5c5b5655 29 (P 0x7873716157) (B 0 44 (P 0x76bab5aeab9e87837f6d) (B 0 30 (P 0x7471706a666258) (B 0x716258 32 (B 0x889c8d8a7b736d6c5a 35 D (B 0 39 D (X 0 LeafCert.inExtraK0))) (B 0x8a6e 35 (B 0x857f7d 39 (P 0x8d8073) (P 0x6f)) (B 0xb5a685 39 (P 0x706f) (K 0x807e73))))))),(P 0x7a75716f63605f5b)]

theorem checkHp1_p42_9_65 : checkKAll (42) (116) 9 65 (Nat.land 0x24020044108961028224 (rangeMask 9 65)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 65)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_65 = true := by rfl

def hp1Cert_p42_9_74 : List CertTree :=
[(B 0xab7c65bebd776b625c5653 17 (P 0x6354) (B 0 29 (P 0x7a78) (B 0 54 (P 0x6f) (B 0 35 (P 0x75) (B 0 30 (B 0x8786807a 44 D (P 0x70)) (B 0x8661 44 (B 0x7f70 24 D (B 0 39 (B 0 50 (B 0 65 (P 0x55) (K 0)) (P 0x64)) (P 0x6f))) (P 0x87807a70))))))),(P 0x8d7e716d686463615d5b),(B 0x77685f5e5c 30 (P 0x7876716b61) (B 0x8d8071 35 (P 0x706b67) (B 0 50 (P 0x7d76746e) (B 0x888576 54 (P 0x898475) (B 0 39 (B 0x8984 29 (P 0x61) (P 0x7a)) (B 0x89 29 (P 0x61) (B 0x7a 44 (P 0x70) (P 0x6b)))))))),(B 0x998a7e716f6864 30 D (B 0 35 (P 0x67) (B 0 39 (P 0x84) (B 0 50 D (B 0 44 (K 0x6b) (K 0x6b)))))),(P 0x807a78716b6865),(P 0x8988836f6b),(B 0x88836f6b 29 (P 0x7f) (K 0)),(B 0x82a97d77716e68 29 D (B 0 35 (P 0x67) (B 0 39 (P 0x83) (B 0 44 (K 0x6b) (K 0x6b))))),(P 0x75716f6864),(B 0xc6ae7c77685f5e 35 (P 0x6766) (B 0 54 (P 0x998a7573645b) (B 0 30 (B 0x877a717065615c 24 D (B 0 29 D (B 0 39 (B 0 44 (B 0 50 D (K 0)) (P 0x6a)) (P 0x73)))) (B 0x73c1b88671 44 D (B 0x88 24 (P 0x5c) (B 0 39 (P 0x6b) (B 0 29 (B 0x61 50 D (K 0)) (B 0x61 50 (K 0x65) (K 0x65)))))))))]

theorem checkHp1_p42_9_74 : checkKAll (42) (125) 9 74 (Nat.land 0x24020044108961028224 (rangeMask 9 74)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 74)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 74)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_74 = true := by rfl

def hp1Cert_p42_9_77 : List CertTree :=
[(B 0x8783807d7a74716e6b6865625c5653504f4d4a47413e 24 (B 0x5b46 65 (P 0x4943) (B 0x43 30 (P 0x66) (P 0x8c8a4c))) (P 0x815b46)),(B 0x7b726c635e5d5b54534f4c4a 30 (P 0x787756) (B 0x7c6d6556 65 D (B 0x4d 44 (P 0x9f858373) (B 0x62 50 (P 0x5c) (P 0x85806a))))),(B 0x5e53504f4d4a49 39 (B 0x8c815b 50 (P 0x52) (B 0x895c 54 (P 0xc7c69a8b807e7d6f) (B 0x807e5d 32 (P 0x58) (P 0x6e67)))) (P 0x6c6b65c7c6c1c08c8174625f)),(P 0x766965605e5b),(B 0x877771706b6665615e5b5653504f4d 32 (P 0x807a73) (P 0x6d)),(P 0x817c767472716e6b655e5b),(P 0x6e6b5d5c5b56),(P 0x746d6b6a676564),(P 0xa080b2a6847d7574716b65),(P 0x6f6e6b655e5b),(B 0x6e65625e5c5653504f4d4a49 30 (P 0x9c988c8a898786837d7a77) (P 0x7baba8988a89837f7d7a4c)),(P 0x9e958d8c8a8983807d7a74716e6b6865625e5c5653504f4d4a4441403e)]

theorem checkHp1_p42_9_77 : checkKAll (42) (128) 9 77 (Nat.land 0x24020044108961028224 (rangeMask 9 77)) (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 77)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 9) (Nat.shiftLeft 1 77)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_9_77 = true := by rfl

def hp0Cert_p42_9 : List (List CertTree) := [hp1Cert_p42_9_17,hp1Cert_p42_9_24,hp1Cert_p42_9_29,hp1Cert_p42_9_32,hp1Cert_p42_9_35,hp1Cert_p42_9_44,hp1Cert_p42_9_50,hp1Cert_p42_9_54,hp1Cert_p42_9_65,hp1Cert_p42_9_74,hp1Cert_p42_9_77]

theorem checkHp0_p42_9 : checkHp0Cert (42) 0x24020044108961028224 9 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [15,17,24,29,30,32,35,39,44,50,54,65,74,77] hp0Cert_p42_9 = true := by
  unfold hp0Cert_p42_9
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_29 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_35 ?_
  refine checkHp0Cert_skip_rem rfl rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_9_77 ?_
  rfl

def hp1Cert_p42_15_17 : List CertTree :=
[]

theorem checkHp1_p42_15_17 : checkKAll (42) (74) 15 17 (Nat.land 0x24020044108961028224 (rangeMask 15 17)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 17)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_17 = true := by rfl

def hp1Cert_p42_15_24 : List CertTree :=
[(P 0x8a88868483)]

theorem checkHp1_p42_15_24 : checkKAll (42) (81) 15 24 (Nat.land 0x24020044108961028224 (rangeMask 15 24)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (peelOutside (81) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 24)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_24 = true := by rfl

def hp1Cert_p42_15_29 : List CertTree :=
[(P 0x7b7a77)]

theorem checkHp1_p42_15_29 : checkKAll (42) (86) 15 29 (Nat.land 0x24020044108961028224 (rangeMask 15 29)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 29)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_29 = true := by rfl

def hp1Cert_p42_15_30 : List CertTree :=
[(B 0x8a8683807f7e7c7b7775 17 (P 0x72) (B 0 24 D (K 0)))]

theorem checkHp1_p42_15_30 : checkKAll (42) (87) 15 30 (Nat.land 0x24020044108961028224 (rangeMask 15 30)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (peelOutside (87) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 30)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_30 = true := by rfl

def hp1Cert_p42_15_32 : List CertTree :=
[(P 0x8b8988858483),(B 0x8683807c7a7877716e67656261 17 (P 0x858160) (P 0x8b8a69))]

theorem checkHp1_p42_15_32 : checkKAll (42) (89) 15 32 (Nat.land 0x24020044108961028224 (rangeMask 15 32)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 32)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_32 = true := by rfl

def hp1Cert_p42_15_35 : List CertTree :=
[(P 0x81807f7d7c77766c6b66),(P 0x7e7d7c776d6b69686762),(P 0x848382807d7c7b777573),(P 0xa4a19e898784838281807d7c7774716e6b)]

theorem checkHp1_p42_15_35 : checkKAll (42) (92) 15 35 (Nat.land 0x24020044108961028224 (rangeMask 15 35)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 35)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_35 = true := by rfl

def hp1Cert_p42_15_39 : List CertTree :=
[(B 0x86838075 29 (P 0x7a) (P 0x7e7c)),(P 0x83817c)]

theorem checkHp1_p42_15_39 : checkKAll (42) (96) 15 39 (Nat.land 0x24020044108961028224 (rangeMask 15 39)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 39)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_39 = true := by rfl

def hp1Cert_p42_15_44 : List CertTree :=
[(P 0x8671),(B 0x7fa69e8984746d66656462 29 D (P 0x8b8583)),(B 0x8d8a7f7e7c777471 24 D (K 0)),(B 0x9c8d8a7e7c777471 24 D (K 0)),(P 0xa083816c6362),(P 0xa6a59e8c8984837d746d666462),(B 0x75716c6a68 32 (B 0xa08177 24 D (B 0x8c80 29 D (B 0 30 D (B 0 35 (P 0x74) (X 0 LeafCert.inExtraK0))))) (P 0x8381807c77))]

theorem checkHp1_p42_15_44 : checkKAll (42) (101) 15 44 (Nat.land 0x24020044108961028224 (rangeMask 15 44)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 44)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_44 = true := by rfl

def hp1Cert_p42_15_50 : List CertTree :=
[(B 0x86716c6a68 29 (B 0x7a 39 (P 0x7e7d70) (B 0x837e70 24 (P 0x8d6e) (P 0x7c6e))) (P 0x73)),(B 0x68625c5553 39 (P 0x7572675d54) (B 0x81 32 (B 0x7f7c7b777672716e6d635a 29 (P 0x8873) (P 0x7a73)) (P 0xa6918c86847c7b776e6c64635b))),(B 0x837a7873716f 30 (P 0x7f7e7d7776) (P 0x8d8a7f7e)),(P 0x8986827f7d7a777675716665625d5c),(P 0x827c7b7a77),(P 0x7f7d7a777675716665625d5c),(P 0x7d7c757268),(B 0x87716d6b685e5c 32 (B 0x7c7776 24 (P 0x88806e) (B 0x89806e 39 (P 0x70) (P 0x83))) (P 0x948b89807c7776))]

theorem checkHp1_p42_15_50 : checkKAll (42) (107) 15 50 (Nat.land 0x24020044108961028224 (rangeMask 15 50)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 50)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_50 = true := by rfl

def hp1Cert_p42_15_54 : List CertTree :=
[(B 0x86716c6866 29 (B 0x83 30 D (P 0x8a)) (P 0x6f)),(P 0x9d928c89767371),(P 0x7a787671),(P 0x7e7b7776),(B 0x9c877671 30 D (P 0x8a)),(B 0x716866 32 (P 0x98897b777672) (P 0x8c8b8a8685777672))]

theorem checkHp1_p42_15_54 : checkKAll (42) (111) 15 54 (Nat.land 0x24020044108961028224 (rangeMask 15 54)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (peelOutside (111) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 54)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_54 = true := by rfl

def hp1Cert_p42_15_65 : List CertTree :=
[(B 0x866c68625d5c5b 44 D (B 0x6d6b 24 (P 0x7f5f) (B 0x83805f 39 (B 0x706e 29 (P 0x7e) (P 0x64)) (P 0x8a6e)))),(B 0x68625f5c56534d49 39 (P 0xc5aaa9a1958d898683818077746e6b65) (B 0x81 50 (P 0xa7a18d898786838077746e6b6555) (B 0x6e55 30 (P 0x7e7b77746b656461584c) (B 0x8665 29 (P 0x77696460574b) (B 0x8d83 32 (P 0x777467645a4e) (B 0x847b7772 44 (P 0x87735a52) (P 0x8b80736b6652))))))),(B 0x786968 30 D (P 0x86)),(B 0x8a7b7a776e6b686564625f5c5b 35 (P 0x66) (P 0x9e89)),(B 0x7b776c 35 (P 0x746a) (B 0x8c6a 30 D (B 0x7f7a 39 (P 0x706e) (P 0x836e)))),(P 0x7f74),(P 0x7c7573706c6b5756),(P 0x948d87807c78776f685a5653),(B 0xa68a7a776e6b686564625f5c5b 35 (P 0x66) (P 0x8d8984)),(B 0x686662 39 D (P 0x7d))]

theorem checkHp1_p42_15_65 : checkKAll (42) (122) 15 65 (Nat.land 0x24020044108961028224 (rangeMask 15 65)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 65)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_65 = true := by rfl

def t_p42_15_74_0 : CertTree := (B 0xc17c7b776e645f5e564f 30 (P 0x868074716b625c) (B 0xa98653 29 (B 0x8d716f52 44 (P 0x807f) (B 0x8062 50 (P 0x8865) (P 0x7f65))) (B 0x716a52 44 (B 0x80 35 (B 0x74 54 (P 0x6b6261) (P 0x58)) (P 0x7f74)) (B 0x888062 54 (P 0x61) (B 0 35 (P 0x58) (B 0x6b 39 (P 0x70) (P 0x74)))))))
theorem ct_p42_15_74_0 : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 24 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) false t_p42_15_74_0 = true := by rfl
private abbrev v_p42_15_74_1 := verifyTree (42) (131) 15 74 14 false (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) 
def t_p42_15_74_1l : CertTree := (P 0x5b)
theorem ct_p42_15_74_1l : v_p42_15_74_1 25 0x4000000000021008000 0x4020044108861008000 0x400080410006000c000800200000 0x4000000000000000000800200000 [(0x4000000000000000000800200000,0)] t_p42_15_74_1l = true := by rfl
def t_p42_15_74_1r : CertTree := (B 0 35 (P 0x8d7e) (B 0 54 (P 0x7658) (B 0 39 (P 0x897e7574) (B 0 50 (P 0x7a675c) (B 0x5c 30 (B 0x7e53 44 (X 0x8d7f61 (LeafCert.neither [21] [(80,[(-23,-1)])] [80] [[(21,1),(35,1),(66,1),(80,2),(95,-1),(110,1)]] 0 1 [(-23,-1)])) (K 0x807f7061)) (B 0xab8d7e53 44 (X 0x61 (LeafCert.inLossNotExtra [21] [(80,[(-23,-1)])] [80] [[(21,1),(35,1),(50,1),(51,1),(65,1),(80,2),(110,1)]])) (K 0x6261)))))))
theorem ct_p42_15_74_1r : v_p42_15_74_1 25 0x4000000000020008000 0x4020044108860008000 0x400080410006000c000800200000 0x4000000000000000000800200000 [(0x4000000000000000000800200000,0)] t_p42_15_74_1r = true := by rfl
def t_p42_15_74_1 : CertTree := (B 0xb8ad8a867c787769605e5756 24 t_p42_15_74_1l t_p42_15_74_1r)
theorem ct_p42_15_74_1 : v_p42_15_74_1 26 0x4000000000020008000 0x4020044108861008000 0x420190c32106084c908804200000 0x4200000000000000000004200000 [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p42_15_74_1 = true :=
  verifyTree_B (Pr1 := 0x4000000000020008000) (Pc1 := 0x4020044108861008000) (rem1 := 0x420190c32106084c908804200000) (m1 := 0x4200000000000000000004200000) (c1 := [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x400080410006000c000800200000) (m2 := 0x4000000000000000000800200000) (c2 := [(0x4000000000000000000800200000,0)]) rfl rfl rfl ct_p42_15_74_1l ct_p42_15_74_1r
theorem ct_p42_15_74_1_k : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 29 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) false t_p42_15_74_1 = true :=
  checkOneKTree_of_verify (Pr2 := 0x4000000000020008000) (Pc2 := 0x4020044108861008000) (r2 := 0x204a0190c32106084c908944224000) (m2 := 0) (c2 := []) (r3 := 0x420190c32106084c908804200000) (m3 := 0x4200000000000000000004200000) (c3 := [(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p42_15_74_1
private abbrev v_p42_15_74_2 := verifyTree (42) (131) 15 74 15 false (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) 
def t_p42_15_74_2l : CertTree := (P 0x85809d8d747165)
theorem ct_p42_15_74_2l : v_p42_15_74_2 25 0x4000000000041008000 0x4020044108841008000 0x420180430086000c000804200000 0x4201800000000000000804200000 [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)] t_p42_15_74_2l = true :=
  verifyTree_P (Pr1 := 0x4020000000041008000) (Pc1 := 0x4020044108841008000) (rem1 := 0x420180430080000c000804200000) (m1 := 0x4201800000000000000804200000) (c1 := [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p42_15_74_2rl : CertTree := (B 0x8070bbb68d7e6f 50 D (B 0 39 (P 0x5c) (B 0 35 (P 0x67) (B 0x76 54 (P 0x58) (X 0 (LeafCert.neither [21] [(80,[(-23,-1)])] [80] [[(21,1),(50,1),(65,-1),(66,1),(80,2),(95,-1),(110,1)]] 0 1 [(-23,-1)]))))))
theorem ct_p42_15_74_2rl : v_p42_15_74_2 24 0x4000000100040008000 0x4000044108840008000 0x420180430086000c000804200000 0x4201800000000000000804200000 [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)] t_p42_15_74_2rl = true := by rfl
def t_p42_15_74_2rrl : CertTree := (P 0xac978883757471)
theorem ct_p42_15_74_2rrl : v_p42_15_74_2 23 0x4000000008040008000 0x4000044008840008000 0x4200804300860008000004200000 0x4200800200020000000004200000 [(0x200020000000000000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)] t_p42_15_74_2rrl = true :=
  verifyTree_P (Pr1 := 0x4000000008040008000) (Pc1 := 0x4000044008840008000) (rem1 := 0x4200804100840008000004200000) (m1 := 0x4200800000000000000004200000) (c1 := [(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_p42_15_74_2rrr : CertTree := (B 0 50 (B 0x716c615c 35 (P 0x8570) (P 0x67)) (B 0xbaac7571615c 35 (P 0x67) (B 0x76 54 (P 0x58) (K 0))))
theorem ct_p42_15_74_2rrr : v_p42_15_74_2 23 0x4000000000040008000 0x4000044000840008000 0x4200804300860008000004200000 0x4200800200020000000004200000 [(0x200020000000000000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)] t_p42_15_74_2rrr = true := by rfl
def t_p42_15_74_2rr : CertTree := (B 0x9c8d7e 39 t_p42_15_74_2rrl t_p42_15_74_2rrr)
theorem ct_p42_15_74_2rr : v_p42_15_74_2 24 0x4000000000040008000 0x4000044008840008000 0x420180430086000c000804200000 0x4201800000000000000804200000 [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)] t_p42_15_74_2rr = true :=
  verifyTree_B (Pr1 := 0x4000000000040008000) (Pc1 := 0x4000044008840008000) (rem1 := 0x420180430086000c000804200000) (m1 := 0x4201800000000000000804200000) (c1 := [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)]) (r2 := 0x4200804300860008000004200000) (m2 := 0x4200800200020000000004200000) (c2 := [(0x200020000000000000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)]) rfl rfl rfl ct_p42_15_74_2rrl ct_p42_15_74_2rrr
def t_p42_15_74_2r : CertTree := (B 0 44 t_p42_15_74_2rl t_p42_15_74_2rr)
theorem ct_p42_15_74_2r : v_p42_15_74_2 25 0x4000000000040008000 0x4020044108840008000 0x420180430086000c000804200000 0x4201800000000000000804200000 [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)] t_p42_15_74_2r = true :=
  verifyTree_B (Pr1 := 0x4000000000040008000) (Pc1 := 0x4000044108840008000) (rem1 := 0x420180430086000c000804200000) (m1 := 0x4201800000000000000804200000) (c1 := [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)]) (r2 := 0x420180430086000c000804200000) (m2 := 0x4201800000000000000804200000) (c2 := [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)]) rfl rfl rfl ct_p42_15_74_2rl ct_p42_15_74_2rr
def t_p42_15_74_2 : CertTree := (B 0x9a8b87867c77695e56534f 24 t_p42_15_74_2l t_p42_15_74_2r)
theorem ct_p42_15_74_2 : v_p42_15_74_2 26 0x4000000000040008000 0x4020044108841008000 0x20420190c32086084c908924204000 0x204200000000000000000024204000 [(0x200000000000000000000020004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)] t_p42_15_74_2 = true :=
  verifyTree_B (Pr1 := 0x4000000000040008000) (Pc1 := 0x4020044108841008000) (rem1 := 0x20420190c32086084c908924204000) (m1 := 0x204200000000000000000024204000) (c1 := [(0x200000000000000000000020004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) (r2 := 0x420180430086000c000804200000) (m2 := 0x4201800000000000000804200000) (c2 := [(0x1000000000000000800000000,0),(0x4000000000000000000000200000,0x800000000000000000000000),(0x200000000000000000004000000,0)]) rfl rfl rfl ct_p42_15_74_2l ct_p42_15_74_2r
theorem ct_p42_15_74_2_k : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 30 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) false t_p42_15_74_2 = true :=
  checkOneKTree_of_verify (Pr2 := 0x4000000000040008000) (Pc2 := 0x4020044108841008000) (r2 := 0x204a0190c32086084c908924224000) (m2 := 0) (c2 := []) (r3 := 0x20420190c32086084c908924204000) (m3 := 0x204200000000000000000024204000) (c3 := [(0x200000000000000000000020004000,0),(0x200000000000000000004000000,0),(0x4000000000000000000000200000,0)]) rfl rfl rfl ct_p42_15_74_2
def t_p42_15_74_3 : CertTree := (P 0x777675706f)
theorem ct_p42_15_74_3 : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 35 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) false t_p42_15_74_3 = true := by rfl
def t_p42_15_74_4 : CertTree := (P 0xb57d7c77716c5e)
theorem ct_p42_15_74_4 : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 39 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) false t_p42_15_74_4 = true := by rfl
def t_p42_15_74_5 : CertTree := (B 0x80b6a99e9a8d8777716f65 24 (P 0x6a) (B 0 35 (P 0x756b) (B 0x6b 39 D (X 0 (LeafCert.inLossNotExtra [21] [(80,[(-23,-1)])] [80] [[(21,1),(50,1),(51,1),(80,2),(110,1)]])))))
theorem ct_p42_15_74_5 : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 44 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) false t_p42_15_74_5 = true := by rfl
def t_p42_15_74_6 : CertTree := (P 0xb57d7c77716c5e)
theorem ct_p42_15_74_6 : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 50 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) true t_p42_15_74_6 = true := by rfl
def t_p42_15_74_7 : CertTree := (P 0x777675706f)
theorem ct_p42_15_74_7 : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 54 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) true t_p42_15_74_7 = true := by rfl
def t_p42_15_74_8 : CertTree := (B 0xc67c7b775f5e4f 29 (P 0x8678696460) (B 0xc16452 30 (P 0xac86716e6b625c) (B 0x867153 44 (P 0x9c9a8773) (P 0x88ae8b807362))))
theorem ct_p42_15_74_8 : checkOneKTree (42) (131) 15 74 0x4020044108961028000 0x4000000000000008000 0x204a0190c32186084c908964224000 65 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) true t_p42_15_74_8 = true := by rfl
def hp1Cert_p42_15_74 : List CertTree := [t_p42_15_74_0,t_p42_15_74_1,t_p42_15_74_2,t_p42_15_74_3,t_p42_15_74_4,t_p42_15_74_5,t_p42_15_74_6,t_p42_15_74_7,t_p42_15_74_8]

theorem checkHp1_p42_15_74 : checkKAll (42) (131) 15 74 (Nat.land 0x24020044108961028224 (rangeMask 15 74)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_74 = true := by
  have hPc : (Nat.land 0x24020044108961028224 (rangeMask 15 74)) = 0x4020044108961028000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) = 0x4000000000000008000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 74)) (42))))) = 0x204a0190c32186084c908964224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_p42_15_74
  refine checkKAll_of_dirs (cs1 := [t_p42_15_74_6,t_p42_15_74_7,t_p42_15_74_8]) (aBits := [17,24,29,30,32,35,39,44]) (bBits := [50,54,65]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_p42_15_74_0 ?_; refine checkKDirList_cons_tree ct_p42_15_74_1_k ?_; refine checkKDirList_cons_tree ct_p42_15_74_2_k ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_p42_15_74_3 ?_; refine checkKDirList_cons_tree ct_p42_15_74_4 ?_; refine checkKDirList_cons_tree ct_p42_15_74_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_p42_15_74_6 ?_; refine checkKDirList_cons_tree ct_p42_15_74_7 ?_; refine checkKDirList_cons_tree ct_p42_15_74_8 ?_; rfl

def hp1Cert_p42_15_77 : List CertTree :=
[(B 0xc18c6bbdba86777468655c56534f4a47 44 (P 0xc2877e665e) (B 0x877e5e 39 (P 0x55) (B 0x8381 32 (P 0x4e) (P 0x726a)))),(P 0x6f6d696867),(P 0xaf8b867b7771685f5c5b5653524f),(P 0x7e7d76605f5c5b),(P 0x7a73726d),(B 0x8677685f5c5b5653524f4a 44 (P 0x83c28774665e) (B 0xb587745e 29 (P 0x7e6f61) (B 0x7f7061 32 (P 0x64) (P 0x73)))),(B 0x775e56534f 29 (P 0x8b8a7e7c786f6d695b58) (B 0 39 (P 0x8a86838074716e6b65625f5c) (B 0 50 (P 0x6c6b6765625f5c) (B 0 54 (P 0x7d7c76726f6e6d6160) (B 0x7d76 30 (B 0x7c71baafa48b8a87868261 24 D (P 0x5c)) (P 0x8b8a86827c716761))))))]

theorem checkHp1_p42_15_77 : checkKAll (42) (134) 15 77 (Nat.land 0x24020044108961028224 (rangeMask 15 77)) (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 15) (Nat.shiftLeft 1 77)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_15_77 = true := by rfl

def hp0Cert_p42_15 : List (List CertTree) := [hp1Cert_p42_15_17,hp1Cert_p42_15_24,hp1Cert_p42_15_29,hp1Cert_p42_15_30,hp1Cert_p42_15_32,hp1Cert_p42_15_35,hp1Cert_p42_15_39,hp1Cert_p42_15_44,hp1Cert_p42_15_50,hp1Cert_p42_15_54,hp1Cert_p42_15_65,hp1Cert_p42_15_74,hp1Cert_p42_15_77]

theorem checkHp0_p42_15 : checkHp0Cert (42) 0x24020044108961028224 15 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [17,24,29,30,32,35,39,44,50,54,65,74,77] hp0Cert_p42_15 = true := by
  unfold hp0Cert_p42_15
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_17 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_24 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_15_77 ?_
  rfl

def hp0Cert_p42_17 : List (List CertTree) :=
[[],[(P 0x6e6564)],[(P 0x8d89888785846b6a69676664),(P 0xa687858382817f7e7d7c7b7775737269676660)],[(P 0x6f),(P 0x706a)],[(P 0x6f6d6c),(B 0x8b87837e7d7c757473726c61 24 (P 0x6b5f) D),(B 0x8a7e7d78777573726d61 24 (P 0x5f) D),(B 0xaf84817d7c77726e 24 (P 0x5f) D)],[(P 0x7a6b),(P 0x747271706c6a6960),(P 0x7f61),(P 0xaea88684837d72)],[(B 0x86817e 32 D (P 0x80)),(B 0x828073ae86837d726d62 24 D D)],[(B 0x846d65635e5d 39 (P 0x7e7d7b60) (B 0x817e7a6f6c 30 (P 0x74) (B 0x7b 32 D (B 0x8c 29 (P 0x7c) (B 0x73 35 D (K 0)))))),(B 0x866d6c 24 (B 0x7e706e6b 29 D (P 0x8d73)) D)],[(B 0x73716c6b66 35 (P 0x7d7675) (P 0x9b8d8c7675)),(B 0x6c6563 24 (B 0x84716e 29 (P 0x736f) (P 0x736f)) D)],[(B 0x5f5e5654 30 (P 0x817b77746e6d6553) (B 0 29 (P 0xacab998a877b786952) (B 0x7b716c5d52 44 (P 0x7c736d6b64615b) (B 0x6d5b 54 (P 0x89826f6b646351) (B 0x63 39 (B 0x7e6e60 32 (B 0 35 D (B 0 50 (K 0) (P 0x73))) (P 0x8d)) (B 0xb18d817e6f 32 D (B 0x8c 35 (P 0x7d6a) (B 0x6a 50 D (K 0x67)))))))))],[(B 0x86776854504c4b 54 (P 0x51) (P 0x7e6f635d))],[(P 0x817b6c6362),(B 0x867768544f4c4b4a 24 (P 0x8c826d6362615f504d) D)]]

theorem checkHp0_p42_17 : checkHp0Cert (42) 0x24020044108961028224 17 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [24,29,30,32,35,39,44,50,54,65,74,77] hp0Cert_p42_17 = true := by rfl

def hp1Cert_p42_24_29 : List CertTree :=
[]

theorem checkHp1_p42_24_29 : checkKAll (42) (95) 24 29 (Nat.land 0x24020044108961028224 (rangeMask 24 29)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 29)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_29 = true := by rfl

def hp1Cert_p42_24_30 : List CertTree :=
[]

theorem checkHp1_p42_24_30 : checkKAll (42) (96) 24 30 (Nat.land 0x24020044108961028224 (rangeMask 24 30)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (peelOutside (96) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 30)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_30 = true := by rfl

def hp1Cert_p42_24_32 : List CertTree :=
[(P 0x8a8969605f),(P 0x86)]

theorem checkHp1_p42_24_32 : checkKAll (42) (98) 24 32 (Nat.land 0x24020044108961028224 (rangeMask 24 32)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 32)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_32 = true := by rfl

def hp1Cert_p42_24_35 : List CertTree :=
[(P 0x7b7a76747371),(P 0x75747371),(B 0x75a98982807e7d7b7a7774726e6b 29 (B 0 30 (P 0x8d8b88) (P 0x87)) (B 0 30 (P 0x87) (P 0x8a88)))]

theorem checkHp1_p42_24_35 : checkKAll (42) (101) 24 35 (Nat.land 0x24020044108961028224 (rangeMask 24 35)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 35)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_35 = true := by rfl

def hp1Cert_p42_24_39 : List CertTree :=
[]

theorem checkHp1_p42_24_39 : checkKAll (42) (105) 24 39 (Nat.land 0x24020044108961028224 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (105) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_39 = true := by rfl

def hp1Cert_p42_24_44 : List CertTree :=
[(P 0x84837f7a78),(B 0x867b7a7874716e6b625f5c 29 (P 0xb0838281807f7e756f6d69) (B 0x8360 32 (P 0x9a8c8a7c) (B 0x899c827c 35 (P 0x7d) (K 0)))),(B 0x8277 29 (P 0x88) (B 0x8c83 35 (P 0x7d) (X 0x7f (LeafCert.inLossNotExtra [39] [(59,[(7,-1)])] [59] [[(39,1),(47,1),(51,1),(59,2),(71,1)]])))),(P 0x7675665d5c),(P 0x75)]

theorem checkHp1_p42_24_44 : checkKAll (42) (110) 24 44 (Nat.land 0x24020044108961028224 (rangeMask 24 44)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 44)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_44 = true := by rfl

def hp1Cert_p42_24_50 : List CertTree :=
[(B 0xb284786f6965 30 (B 0x877f7a75 32 (P 0x8c8a76) (P 0x8a858076)) (P 0x998a877f7b71)),(B 0x86787471706e6b6665625c5b 32 (P 0x887c76) (B 0xa2828076 35 D (B 0x85 39 D (K 0)))),(B 0x847b726d6c65 39 (P 0x6f6e) (B 0xa27e 30 (P 0x7c) (B 0x908d8a88 35 D (K 0)))),(P 0x817e7d7574736f6e),(P 0x726f6e),(B 0x867a787471706e6b5e5c5b 39 (P 0x8d) (B 0x83 35 (P 0x85) (B 0 32 (X 0x8c76 (LeafCert.inLossNotExtra [39] [(59,[(7,-1)])] [59] [[(39,1),(47,1),(51,1),(59,2),(65,1),(71,1),(77,1)]])) (K 0x828076))))]

theorem checkHp1_p42_24_50 : checkKAll (42) (116) 24 50 (Nat.land 0x24020044108961028224 (rangeMask 24 50)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 50)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_50 = true := by rfl

def hp1Cert_p42_24_54 : List CertTree :=
[(P 0x837a767371),(P 0x8c8a8982807a7673),(P 0x7d7c7a76),(P 0x807e7c7a76),(B 0x8471 32 (B 0x7b7672 30 (P 0x70) (P 0x7a)) (P 0x8c8a7c7672))]

theorem checkHp1_p42_24_54 : checkKAll (42) (120) 24 54 (Nat.land 0x24020044108961028224 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (120) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_54 = true := by rfl

def hp1Cert_p42_24_65 : List CertTree :=
[(B 0x7869605f5b5756 30 (B 0xb1ab87776553 32 (P 0x746d67) (B 0x8a67 54 (P 0x7c6f) (P 0x836f))) (P 0x998a877b65)),(B 0xab877b7765645f5c5b 44 (B 0x8674 35 (P 0x7f) (B 0x7f 32 (B 0 54 D (P 0x76)) (P 0x73))) (B 0xb19a86 39 (P 0x7a) (B 0x7a74 32 (P 0x6d67) (B 0x8b67 35 (P 0x7670) (B 0x8d70 50 D (B 0 54 (P 0x6a) (K 0))))))),(B 0x7b716c65635f5b5a56 54 (B 0x8a726b60 44 (P 0x7e74) (P 0x807e73)) (B 0x72 35 (P 0x9f8c8b896b6a58) (B 0x8c89 39 (P 0x6f) (B 0x8d7e6b 50 D (B 0x6e 44 (X 0x74 (LeafCert.inLossNotExtra [39] [(59,[(-6,1)])] [59] [[(39,1),(47,1),(51,1),(59,2),(71,1),(80,1),(92,1)]])) (K 0x7473)))))),(B 0xb28c897e75716f65645f5d5b 39 (P 0x726e) (P 0x9f918d81)),(B 0x8c817d74716e6c655f5c56 35 (P 0xb19e8d8b827a76756f64) (P 0x7e7a756b676460)),(B 0x9c878674 35 (P 0x8a7e) (B 0x7e 39 D (K 0x82))),(B 0x8c817d74716e6c655f5c56 35 (P 0xb89e8d8b827a76756f6b) (P 0x7e7a756b676460)),(P 0x8985807f7c7675716f6b635f5d5b)]

theorem checkHp1_p42_24_65 : checkKAll (42) (131) 24 65 (Nat.land 0x24020044108961028224 (rangeMask 24 65)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 65)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_65 = true := by rfl

def hp1Cert_p42_24_74 : List CertTree :=
[(B 0x776968605750 30 (P 0x716f6b4a) (B 0x807cbeba8a71 54 (P 0x66) (B 0x8d8b836f 39 (P 0x755c) (P 0x847a5c)))),(P 0x8786807a7674716b686562),(B 0x8c8b736a6866645f5b565250 39 (P 0x53) (P 0x8174)),(B 0x9e8077746e6864625f5e 50 (P 0x7667) (B 0x7665 54 (B 0xa2898475 44 (P 0x6b) (P 0x61)) (B 0x89847a75 44 (P 0x61) (P 0x6b)))),(P 0x7f7e7473706e6b6a68666462),(P 0x8c827f7d7574736e6c6b6867645e),(P 0x757473706e6b6a68666462),(B 0xc1867b7768645f5652 39 (P 0x767453) (B 0x807cc0bebaaf81 35 (P 0x58) (P 0x8b76)))]

theorem checkHp1_p42_24_74 : checkKAll (42) (140) 24 74 (Nat.land 0x24020044108961028224 (rangeMask 24 74)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (peelOutside (140) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 74)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_74 = true := by rfl

def hp1Cert_p42_24_77 : List CertTree :=
[(P 0x6f69),(B 0x8777625f5e5c5b53504f4d 39 (P 0x8b746e55) (B 0x81746a 32 (P 0x8c8a6d67) (B 0x826d67 54 (P 0x83) (P 0x7c)))),(P 0x9a8c7b6d6a),(P 0x74),(B 0x7b716b65625f5e5c5b5853 39 (P 0x74736e6a) (P 0xa09a84746a)),(B 0x8c7768625f5e5c53504f4d4a 30 (B 0x878671 65 (P 0x82b5a789706b5b58) (B 0xb5a78974706d6b5b52 39 (P 0x6e) (P 0x85))) (P 0x827c67bbafa48786654c))]

theorem checkHp1_p42_24_77 : checkKAll (42) (143) 24 77 (Nat.land 0x24020044108961028224 (rangeMask 24 77)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 77)) (42))))) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) hp1Cert_p42_24_77 = true := by rfl

def hp0Cert_p42_24 : List (List CertTree) := [hp1Cert_p42_24_29,hp1Cert_p42_24_30,hp1Cert_p42_24_32,hp1Cert_p42_24_35,hp1Cert_p42_24_39,hp1Cert_p42_24_44,hp1Cert_p42_24_50,hp1Cert_p42_24_54,hp1Cert_p42_24_65,hp1Cert_p42_24_74,hp1Cert_p42_24_77]

theorem checkHp0_p42_24 : checkHp0Cert (42) 0x24020044108961028224 24 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [29,30,32,35,39,44,50,54,65,74,77] hp0Cert_p42_24 = true := by
  unfold hp0Cert_p42_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_29 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_30 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_32 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_35 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_44 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_74 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_p42_24_77 ?_
  rfl

def hp0Cert_p42_29 : List (List CertTree) :=
[]

theorem checkHp0_p42_29 : checkHp0Cert (42) 0x24020044108961028224 29 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [30,32,35,39,44,50,54,65,74,77] hp0Cert_p42_29 = true := by rfl

def hp0Cert_p42_30 : List (List CertTree) :=
[]

theorem checkHp0_p42_30 : checkHp0Cert (42) 0x24020044108961028224 30 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [32,35,39,44,50,54,65,74,77] hp0Cert_p42_30 = true := by rfl

def hp0Cert_p42_32 : List (List CertTree) :=
[]

theorem checkHp0_p42_32 : checkHp0Cert (42) 0x24020044108961028224 32 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [35,39,44,50,54,65,74,77] hp0Cert_p42_32 = true := by rfl

def hp0Cert_p42_35 : List (List CertTree) :=
[]

theorem checkHp0_p42_35 : checkHp0Cert (42) 0x24020044108961028224 35 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [39,44,50,54,65,74,77] hp0Cert_p42_35 = true := by rfl

def hp0Cert_p42_39 : List (List CertTree) :=
[]

theorem checkHp0_p42_39 : checkHp0Cert (42) 0x24020044108961028224 39 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [44,50,54,65,74,77] hp0Cert_p42_39 = true := by rfl

def hp0Cert_p42_44 : List (List CertTree) :=
[]

theorem checkHp0_p42_44 : checkHp0Cert (42) 0x24020044108961028224 44 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [50,54,65,74,77] hp0Cert_p42_44 = true := by rfl

def hp0Cert_p42_50 : List (List CertTree) :=
[]

theorem checkHp0_p42_50 : checkHp0Cert (42) 0x24020044108961028224 50 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [54,65,74,77] hp0Cert_p42_50 = true := by rfl

def hp0Cert_p42_54 : List (List CertTree) :=
[]

theorem checkHp0_p42_54 : checkHp0Cert (42) 0x24020044108961028224 54 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [65,74,77] hp0Cert_p42_54 = true := by rfl

def hp0Cert_p42_65 : List (List CertTree) :=
[]

theorem checkHp0_p42_65 : checkHp0Cert (42) 0x24020044108961028224 65 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [74,77] hp0Cert_p42_65 = true := by rfl

def hp0Cert_p42_74 : List (List CertTree) :=
[]

theorem checkHp0_p42_74 : checkHp0Cert (42) 0x24020044108961028224 74 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [77] hp0Cert_p42_74 = true := by rfl

def hp0Cert_p42_77 : List (List CertTree) :=
[]

theorem checkHp0_p42_77 : checkHp0Cert (42) 0x24020044108961028224 77 (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) [] hp0Cert_p42_77 = true := by rfl

def treeCert_p42 : List (List (List CertTree)) := [hp0Cert_p42_2,hp0Cert_p42_5,hp0Cert_p42_9,hp0Cert_p42_15,hp0Cert_p42_17,hp0Cert_p42_24,hp0Cert_p42_29,hp0Cert_p42_30,hp0Cert_p42_32,hp0Cert_p42_35,hp0Cert_p42_39,hp0Cert_p42_44,hp0Cert_p42_50,hp0Cert_p42_54,hp0Cert_p42_65,hp0Cert_p42_74,hp0Cert_p42_77]

theorem checkTree_p42 : checkForSCert (42) (inExtraK0 (42)) (inExtra (42)) (inLoss (42)) treeCert_p42 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(42 : Int))) = 0x24020044108961028224 := by rfl
  have hA : (Nat.land 0x24020044108961028224 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x24020044108961028224 = [2,5,9,15,17,24,29,30,32,35,39,44,50,54,65,74,77] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p42
  refine checkForSCertLoop_cons checkHp0_p42_2 ?_
  refine checkForSCertLoop_cons checkHp0_p42_5 ?_
  refine checkForSCertLoop_cons checkHp0_p42_9 ?_
  refine checkForSCertLoop_cons checkHp0_p42_15 ?_
  refine checkForSCertLoop_cons checkHp0_p42_17 ?_
  refine checkForSCertLoop_cons checkHp0_p42_24 ?_
  refine checkForSCertLoop_cons checkHp0_p42_29 ?_
  refine checkForSCertLoop_cons checkHp0_p42_30 ?_
  refine checkForSCertLoop_cons checkHp0_p42_32 ?_
  refine checkForSCertLoop_cons checkHp0_p42_35 ?_
  refine checkForSCertLoop_cons checkHp0_p42_39 ?_
  refine checkForSCertLoop_cons checkHp0_p42_44 ?_
  refine checkForSCertLoop_cons checkHp0_p42_50 ?_
  refine checkForSCertLoop_cons checkHp0_p42_54 ?_
  refine checkForSCertLoop_cons checkHp0_p42_65 ?_
  refine checkForSCertLoop_cons checkHp0_p42_74 ?_
  refine checkForSCertLoop_cons checkHp0_p42_77 ?_
  rfl

def hp0Cert_p44_0 : List (List CertTree) :=
[[],[(P 0x857b7876)],[(P 0x8e8b8a878582787673726f6a69)],[(P 0x72b2af9d998a88827f7b76736d64),(B 0x9c8e887673706a64 15 (P 0x9d998d8a7b6c63) (P 0x756f6c63))],[(B 0x75736f6d6c6a6664 30 (P 0x88877e) (B 0x978d 21 (P 0x69) (P 0x7872))),(P 0x726f6d6c6a),(P 0x726f6d6c6a),(P 0x7f73bab48e8576756f6d66605e)],[(B 0x7066645e5b585755 30 (P 0x7c786d6c6a63) (B 0x8d7e786963 21 D (P 0x736a5a))),(B 0x705e5b585755 42 (P 0xb2af9f99948b76665d) (B 0xb48b7f665d 15 (P 0x878481736d54) (B 0xac8887816d54 30 (P 0x5a) (K 0x69)))),(P 0x605e5d),(B 0x7f76706a665e5d5b585755 15 (P 0x7c756d6c64) (B 0x85816d6c64 30 (P 0x605a) (K 0x825a))),(B 0x7066645e5b585755 42 (P 0x87817c766f6c5d) (B 0x6f6d5d 21 (P 0x8281736a5a) (B 0xa688876a5a 30 D (K 0))))],[(B 0x6c675e5d5855544f4e 21 (B 0x5b 51 (B 0xbba682766f6051 30 D (B 0 42 D (P 0x6d))) (P 0xb5ab8b8a8778646051)) (B 0xbeaf846a 51 (P 0x7873726964) (B 0x78 42 (B 0 30 (P 0xbaac9c8e) (P 0x7e70)) (B 0xba7f 30 (P 0x7e7372) (P 0x817372))))),(P 0x847f73726a696764605e5b585554),(P 0x706c6a67),(P 0x706c6a67),(P 0x857f73726a696764605e5b585554),(B 0x84706f605b5a5855484645 15 (P 0x7e7872635e5d) (B 0x5e 30 (B 0x73726a64 21 D (B 0 42 (P 0x6c) (B 0 51 D (X 0 LeafCert.inExtraK0)))) (P 0xa6968d73)))]]

theorem checkHp0_p44_0 : checkHp0Cert (44) 0x1040008040040208001 0 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [15,21,30,42,51,66,72] hp0Cert_p44_0 = true := by rfl

def hp0Cert_p44_15 : List (List CertTree) :=
[[],[(P 0xa0978e8d8b888582817b78756f6d6c69676664)],[(B 0x9a8b858276736f6d6a67645d 30 (X 0xa388817e786660 LeafCert.inExtraK0) (P 0x8887817e7b78756c6360)),(K 0xa3a09d8e8a8887858278767573706f6d69676463)],[(B 0x88a99c8e8b8a85847f7c73706a67645e5857 30 (B 0x78 42 (P 0x72) (P 0x6c)) (P 0x8178)),(P 0x888782817e7c7b7875736d6c69676664),(B 0x887eb5b2b1a98e85847f766f6a6766645d5b5857 30 (P 0x5a) (K 0x817b7863))],[(B 0xb4ab8b84706766645e5d5b 42 (P 0x7e7b6f6c) (P 0x82817b6c)),(P 0x7e7c787372706a69676664),(B 0x85827b73706f 30 D (K 0)),(P 0x7e7c787372706a69676664)],[(B 0xb484705e5d585554 30 (P 0xbab7b5aca98e8a7b6c5a) (P 0x9d998e8b8a675a)),(B 0x5855 42 (B 0x7fcdafa98a7bc185766c6461 21 (P 0x88848273725a) (B 0x82817e5a 51 (P 0x876d) (X 0x6d LeafCert.inExtraK0))) (B 0x70cdb7a98e857b766c5d 21 (P 0x84817e7372645e5a) (B 0x8782ac817e73645e 51 (P 0x69) (K 0x6d)))),(B 0x7c7567605b58 21 (P 0x8d8b7f6d6a645e) (P 0xbbacab9c8b877f6d6a69645e)),(B 0xb7b4b18b8470696460575554 42 (P 0x7e7b78) (P 0x827b78))]]

theorem checkHp0_p44_15 : checkHp0Cert (44) 0x1040008040040208001 15 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [21,30,42,51,66,72] hp0Cert_p44_15 = true := by rfl

def hp0Cert_p44_21 : List (List CertTree) :=
[[(P 0x878584827f787675736f6d6c6a6663605e5d5b)],[(P 0x84817f7e7c7b767573706d6c6a69666463605e)],[(B 0xa9968d8b7f7c7673706d6c6a67645e5b 42 (P 0x6f) D),(P 0x88878582817f7e78767372706f6d6a5d5b),(B 0x8d8b847c706a6664605e5755 42 (P 0x7b786f5d) D)],[(B 0xab7c7b766d6c6a696764605e5d5b 42 (B 0x8a 51 (P 0x78) (X 0 LeafCert.inExtraK0)) D),(P 0x7e7873706d6c6a696766),(B 0xb4847b70 30 (P 0x7f736d6c) (P 0x8e8d736c))]]

theorem checkHp0_p44_21 : checkHp0Cert (44) 0x1040008040040208001 21 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [30,42,51,66,72] hp0Cert_p44_21 = true := by rfl

def hp0Cert_p44_30 : List (List CertTree) :=
[[],[(P 0x7e7c6f6d)],[(B 0xa285827b7673706c6a6766635e5a 51 (P 0x75726f695b) (X 0x6f69 (LeafCert.neither [21] [(81,[(-7,1),(5,-1),(15,1)]),(59,[(-7,1),(5,-1)]),(35,[(-7,1)]),(57,[(-21,-1)])] [81] [[(21,1),(35,1),(47,1),(57,2),(59,1),(71,1),(81,2),(95,2),(105,1),(107,-1),(119,1)]] 0 1 [(-21,-2),(-7,3),(5,-2),(15,2)])))],[(B 0x8d8a857f7e787672706f6c6a6766605d 51 D (K 0)),(B 0x8daba28b84766d6a6764605e5d58 42 (B 0x8a7e786f 51 (P 0x69) (X 0 LeafCert.inExtraK0)) D)]]

theorem checkHp0_p44_30 : checkHp0Cert (44) 0x1040008040040208001 30 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [42,51,66,72] hp0Cert_p44_30 = true := by rfl

def hp0Cert_p44_42 : List (List CertTree) :=
[[],[(P 0x85827b757372706f6d696664)],[(P 0x6d6c6a67666463),(P 0x827f7c7b787372706f6c)]]

theorem checkHp0_p44_42 : checkHp0Cert (44) 0x1040008040040208001 42 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [51,66,72] hp0Cert_p44_42 = true := by rfl

def hp0Cert_p44_51 : List (List CertTree) :=
[]

theorem checkHp0_p44_51 : checkHp0Cert (44) 0x1040008040040208001 51 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [66,72] hp0Cert_p44_51 = true := by rfl

def hp0Cert_p44_66 : List (List CertTree) :=
[]

theorem checkHp0_p44_66 : checkHp0Cert (44) 0x1040008040040208001 66 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [72] hp0Cert_p44_66 = true := by rfl

def hp0Cert_p44_72 : List (List CertTree) :=
[]

theorem checkHp0_p44_72 : checkHp0Cert (44) 0x1040008040040208001 72 (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) [] hp0Cert_p44_72 = true := by rfl

def treeCert_p44 : List (List (List CertTree)) := [hp0Cert_p44_0,hp0Cert_p44_15,hp0Cert_p44_21,hp0Cert_p44_30,hp0Cert_p44_42,hp0Cert_p44_51,hp0Cert_p44_66,hp0Cert_p44_72]

theorem checkTree_p44 : checkForSCert (44) (inExtraK0 (44)) (inExtra (44)) (inLoss (44)) treeCert_p44 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(44 : Int))) = 0x1040008040040208001 := by rfl
  have hA : (Nat.land 0x1040008040040208001 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1040008040040208001 = [0,15,21,30,42,51,66,72] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_p44
  refine checkForSCertLoop_cons checkHp0_p44_0 ?_
  refine checkForSCertLoop_cons checkHp0_p44_15 ?_
  refine checkForSCertLoop_cons checkHp0_p44_21 ?_
  refine checkForSCertLoop_cons checkHp0_p44_30 ?_
  refine checkForSCertLoop_cons checkHp0_p44_42 ?_
  refine checkForSCertLoop_cons checkHp0_p44_51 ?_
  refine checkForSCertLoop_cons checkHp0_p44_66 ?_
  refine checkForSCertLoop_cons checkHp0_p44_72 ?_
  rfl

end Gk04
