import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m18_29_84 : List CertTree :=
[(P 0x8b6e8e696654514e4b483f),(B 0x5754514e4c4b 44 (P 0x52) (P 0x6052)),(P 0x474543),(P 0x58575452514e4c4b),(P 0x615c5b5854514c4b49),(P 0x4f),(B 0x6c5d54514c4b4543 57 D (B 0x7b6e63 44 D (B 0 65 (P 0x46) (B 0 50 (X 0x48 LeafCert.inExtraK0) (X 0x48 LeafCert.inExtraK0))))),(B 0x53514a4543413c 65 (B 0x6f6d625f5746 44 D (B 0x5b 39 (P 0x3d) (B 0 50 D (B 0 57 D (B 0 72 (X 0 LeafCert.inExtraK0) (P 0x3f)))))) (P 0x63625f8c61574b46))]

theorem checkHp1_m18_29_84 : checkKAll (-18) (95) 29 84 (Nat.land 0x4208901021020204908920000000 (rangeMask 29 84)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (peelOutside (95) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 84)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_29_84 = true := by rfl

def hp1Cert_m18_29_92 : List CertTree :=
[(P 0x5552504e),(B 0x8b56504f4e444342 65 (P 0x5b5249) (P 0x8e6a64))]

theorem checkHp1_m18_29_92 : checkKAll (-18) (103) 29 92 (Nat.land 0x4208901021020204908920000000 (rangeMask 29 92)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (peelOutside (103) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 92)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_29_92 = true := by rfl

def hp1Cert_m18_29_95 : List CertTree :=
[(P 0x524e4d),(B 0x42413c392f 84 (P 0x3f33) D),(B 0x6b664d45413c3a3834 72 (B 0x6c6854514b 57 D (B 0x63 32 D (B 0 44 D (B 0 65 (P 0x46) (B 0 50 (X 0x3d LeafCert.inExtraK0) (X 0x3d LeafCert.inExtraK0)))))) (P 0x3f)),(P 0x524e4d)]

theorem checkHp1_m18_29_95 : checkKAll (-18) (106) 29 95 (Nat.land 0x4208901021020204908920000000 (rangeMask 29 95)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 95)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_29_95 = true := by rfl

def hp1Cert_m18_29_99 : List CertTree :=
[(B 0x8e694e4b45423c39 95 (P 0x46) (P 0x55)),(B 0x4e4b4845403d3c 72 (P 0x635d) (P 0x8e63)),(P 0x4e38373634302f2e2d2827),(P 0x52514e4c4b4845),(B 0x5755423c3934 44 (P 0x514c4b453d) (B 0x97665d5143 57 (P 0x454037) (P 0x4e4c4537))),(P 0x53504e49484542403c3a39),(P 0x3f),(B 0x836e686362554f4b49423a39 44 (P 0x51) (P 0x51)),(P 0x54534b4a45423d3c),(P 0x57514e4c4b4845),(P 0x5f504e4b32302d),(B 0x4b4542413c36302f2d 39 (P 0x32) (B 0x608f5c4d38 35 (P 0x2a) (P 0x665d5043342e)))]

theorem checkHp1_m18_29_99 : checkKAll (-18) (110) 29 99 (Nat.land 0x4208901021020204908920000000 (rangeMask 29 99)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 99)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_29_99 = true := by rfl

def hp1Cert_m18_29_105 : List CertTree :=
[(B 0x694e3f3c3633312a 57 (P 0x6f44) (B 0 72 (P 0x90605d5a5754514b4542) (B 0 77 (P 0x6d6c4341) (B 0 92 (P 0x655643) (B 0 65 (P 0x938c826d4b4542) (B 0 84 (P 0x82816f6d) (B 0 44 (P 0x6c625a524b454234) (B 0x9d6c5a524b3a3734 35 (B 0x54 99 (P 0x585145) D) (P 0x5b54))))))))),(B 0x9e4e48403f3c3a37 72 (P 0x6257514f4b) (B 0x9d63 44 (P 0x4b) (P 0x524b))),(P 0x4e4d47463f),(B 0x5a4e4b3f3c37 35 (P 0x7e6c61605d42403d) (B 0 72 (P 0x9e9d8f8e876c68635446) (B 0x8f806246 39 (P 0x4c47) (P 0x9d524c)))),(B 0x9894665a4e4b3f3c 35 (P 0x49) D),(P 0x6c5f),(P 0x4b),(B 0x986e665a4e4b3f3c 65 (P 0x52) (P 0x6560)),(B 0x5f5650 44 D (P 0x4b)),(P 0x6b5c55534e4d463f),(B 0x9e634e483f3c3a37 72 (P 0x875d574f4b) (B 0x5d4f 44 (P 0x4b3d) (B 0x4b 65 (P 0x5652) (P 0x605752))))]

theorem checkHp1_m18_29_105 : checkKAll (-18) (116) 29 105 (Nat.land 0x4208901021020204908920000000 (rangeMask 29 105)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 105)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 105)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_29_105 = true := by rfl

def hp1Cert_m18_29_110 : List CertTree :=
[(B 0x694e322d282524201e19 105 (P 0x5594524d4443403f3e3c12) (B 0x4b3c 39 (P 0x4442413e17) (B 0x5c4d3e 57 (P 0x565329) (B 0 72 (P 0x65636233) (B 0 84 (P 0x6e6c665444362a) (B 0 99 (P 0x454218) D)))))),(B 0x4f4e44403c3733322e2d 39 (P 0x47413e2f) (B 0x4d3e 77 (P 0x49463d) (P 0x97645e55))),(P 0x4e4d4b474443),(B 0x6b645c554d4c4b46413e3c3734322d2b282524201f 50 (P 0x5822) (P 0x7f6d43)),(B 0x4d3e3c37322d29 84 (B 0x665c5148332a 72 (B 0x6c685f5444 44 D (B 0 57 D (B 0 65 D (B 0x6f 77 (P 0x3a) (X 0 LeafCert.inExtraK0))))) (P 0x3f)) D),(B 0x6c66605c5451483e3c37 72 (B 0x5f44 44 D (B 0 57 D (B 0 65 (B 0x6f3d 77 (X 0 LeafCert.inExtraK0) (P 0x3a)) (B 0x6f3d 77 (P 0x3a) (X 0 LeafCert.inExtraK0))))) (P 0x3f)),(B 0x6d645c554d4c4b46413e3c3734322e2d2b282524201f 65 (P 0x5b) (P 0x615b)),(B 0x514d423e3c322d2b2924201c 57 (P 0x35302c) (P 0x5f524b4334bbb06c5d56454137)),(B 0x4e3f3c37 39 (P 0x474644413e38) (B 0x5c5a4d443e 57 (B 0x8e655f59 72 D (P 0x5d)) (P 0x53)))]

theorem checkHp1_m18_29_110 : checkKAll (-18) (121) 29 110 (Nat.land 0x4208901021020204908920000000 (rangeMask 29 110)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_29_110 = true := by rfl

def hp0Cert_m18_29 : List (List CertTree) := [hp1Cert_m18_29_84,hp1Cert_m18_29_92,hp1Cert_m18_29_95,hp1Cert_m18_29_99,hp1Cert_m18_29_105,hp1Cert_m18_29_110]

theorem checkHp0_m18_29 : checkHp0Cert (-18) 0x4208901021020204908920000000 29 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [32,35,39,44,47,50,57,65,72,77,84,92,95,99,105,110] hp0Cert_m18_29 = true := by
  unfold hp0Cert_m18_29
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_29_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_29_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_29_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_29_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_29_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_29_110 ?_
  rfl

def hp1Cert_m18_32_84 : List CertTree :=
[(B 0x69663934302b 65 (P 0x5755524f4d483f) (B 0xa66b3d 44 (P 0x525143) (B 0xa9a16143 57 (P 0x5e5a5755514c40) (B 0x5e5551926d42 47 (P 0x6a63) (B 0x634c 72 D (B 0 77 (P 0x31) (B 0 39 (P 0x2e) (K 0x5857)))))))),(P 0x4d4c484443403f3e3d3a),(P 0x826c646154524e4c484643),(B 0x6f6b6966574e48453a 39 (P 0x55545146403d) (B 0x8b856d64605f543d 44 D (B 0x4f4c 57 (P 0x40) (K 0)))),(P 0x59555453494843),(B 0x6957524d48433f 39 D (B 0x6e6d6b615f5e5551493d 44 D (B 0 57 (P 0x40) (K 0)))),(B 0x6660544e4c484643 39 (P 0x655c51) (B 0x6358 47 D (B 0x5b 57 D (B 0 65 (P 0x49) (X 0 LeafCert.inExtraK0))))),(B 0x666254534a48403d3a 65 (B 0x6f645b5755463f 44 (P 0x49) (B 0 57 D (B 0 72 (X 0 LeafCert.inExtraK0) (P 0x42)))) (P 0x6358a19a816b57))]

theorem checkHp1_m18_32_84 : checkKAll (-18) (98) 32 84 (Nat.land 0x4208901021020204908920000000 (rangeMask 32 84)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 84)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_32_84 = true := by rfl

def hp1Cert_m18_32_92 : List CertTree :=
[(B 0x564f4c4544403d3b 84 (B 0x8c6657513f 57 (P 0x5a50) (P 0x6550)) D),(B 0x8f5e5c5654534f4c484442403b3a363231 57 (P 0x5a50) (P 0x6550))]

theorem checkHp1_m18_32_92 : checkKAll (-18) (106) 32 92 (Nat.land 0x4208901021020204908920000000 (rangeMask 32 92)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (peelOutside (106) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 92)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_32_92 = true := by rfl

def hp1Cert_m18_32_95 : List CertTree :=
[(B 0x413f39383431302f25 39 (P 0x57504f4e4d4c23) (B 0x5c534d372e 84 (B 0x9d906b6657545127 47 D (B 0x4c 57 (P 0x35) (B 0x40 44 D (B 0 65 D (B 0 72 D (K 0)))))) D)),(P 0x625c4e),(B 0x6b664d413f383431302f 65 (P 0x4948463d) (B 0x6157483d 35 (P 0x2a) (B 0x49 57 (P 0x4435) (B 0x5150 44 (P 0x43) (B 0x37 72 (B 0x4e4c 47 D (X 0 LeafCert.inExtraK0)) (B 0x5f4e42 47 (K 0x4c2b) (K 0x4c2b))))))),(P 0x5e504f4e22)]

theorem checkHp1_m18_32_95 : checkKAll (-18) (109) 32 95 (Nat.land 0x4208901021020204908920000000 (rangeMask 32 95)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 95)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_32_95 = true := by rfl

def hp1Cert_m18_32_99 : List CertTree :=
[(B 0x69484540 44 (P 0x615d4e43) (B 0xa343 47 D (B 0 72 (P 0x55514e4b) (B 0x4e 57 (P 0x6f6d655a) (B 0 65 (P 0x524f) (B 0 84 (P 0x5e5754514f423f) (P 0x886a6660575451423f))))))),(P 0x58534e3e3d3a39),(B 0x5a524645433f393734 57 (P 0x595640) (B 0x8f615d40 72 (P 0x65644e) (B 0x806c64 65 (P 0x48) (P 0x5e)))),(P 0x5f5b5754514f4e484542403f3d),(P 0x5a59554c464544),(P 0x54524e4d49),(P 0x6e6d6c655d4e4b4645),(B 0x4541 65 (P 0x5554534e4c48463f) (P 0x8c816e5748)),(P 0x6f646357544e484542403f3d),(B 0x9457534f484542403d3a39 65 (P 0x51) (P 0x8166)),(B 0x45413f3d39383431302f 65 (P 0x4d494846) (P 0x6e66615c5748))]

theorem checkHp1_m18_32_99 : checkKAll (-18) (113) 32 99 (Nat.land 0x4208901021020204908920000000 (rangeMask 32 99)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 99)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_32_99 = true := by rfl

def hp1Cert_m18_32_105 : List CertTree :=
[(B 0x69392d 39 (P 0x5c524d432019) (B 0x19 95 (P 0x655a51958d8c625c4d43413f3c3734312f2e251c) (B 0x251c 92 (P 0x555350464442403f3c1f) (B 0x3428 57 (P 0x6f4f46442b) (B 0x402b 72 (P 0x5ea99e625d5a4e4b3c) (B 0x423c 77 (P 0x6c624946432e) (B 0x37 65 (P 0xa394836b645f5a544e45) (B 0x3a 44 (P 0x549d98928f615a524b3f1e) (B 0x88615a524b43 84 (P 0x6d6b543f2a27) (B 0x8f543f2a27 99 (P 0x5d4e18) D)))))))))),(P 0x514d201b),(B 0x52514b4945 84 (B 0x54 65 D (P 0x6b)) D),(P 0x946f69605a55524e4b49453c37312a2825),(P 0x9a887c746d6b69665d5755514b49433d3c3736312d2a28),(B 0x95625c4d413f3c38312d2a25 44 (P 0x1e) (P 0x655a37)),(P 0x8e5a574f4542403f)]

theorem checkHp1_m18_32_105 : checkKAll (-18) (119) 32 105 (Nat.land 0x4208901021020204908920000000 (rangeMask 32 105)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 105)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 105)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_32_105 = true := by rfl

def hp1Cert_m18_32_110 : List CertTree :=
[(B 0x69393227201e16 57 (P 0x6f655f5653504d41403e29) (B 0 105 (P 0x534f4442403f3e3c15) (B 0 72 (P 0x60a2836c654e4036) (B 0 99 (P 0x63a24f45444342403f1b) (B 0x4533 84 (P 0x5e55a3916c6657514e403f2a) D))))),(B 0x534e4441403f 99 (P 0x4d4c4542) (B 0x4c45 84 (B 0x51 65 D (P 0x6b)) D)),(B 0x9a58b89d695c5a4d413f3e3a3432302e27201e 84 (P 0x5236312a) D),(P 0x5b55),(P 0x766c65948a69534d413f3e3a35302e),(B 0x66605c545141403f3e3a 72 (B 0x5f44 47 D (B 0 65 (B 0x6f57 77 (X 0 LeafCert.inExtraK0) (P 0x3d)) (B 0x6f57 77 (P 0x3d) (X 0 LeafCert.inExtraK0)))) (P 0x42)),(P 0x5b55),(B 0x4d453f3e3a3231302e29 44 (P 0x5f5a58524643413433) (B 0x524e41373328 72 (P 0x4442) (P 0x6b4642))),(B 0x444240 39 (P 0x5f534d41) (P 0x5d4d4c41))]

theorem checkHp1_m18_32_110 : checkKAll (-18) (124) 32 110 (Nat.land 0x4208901021020204908920000000 (rangeMask 32 110)) (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 32) (Nat.shiftLeft 1 110)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_32_110 = true := by rfl

def hp0Cert_m18_32 : List (List CertTree) := [hp1Cert_m18_32_84,hp1Cert_m18_32_92,hp1Cert_m18_32_95,hp1Cert_m18_32_99,hp1Cert_m18_32_105,hp1Cert_m18_32_110]

theorem checkHp0_m18_32 : checkHp0Cert (-18) 0x4208901021020204908920000000 32 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [35,39,44,47,50,57,65,72,77,84,92,95,99,105,110] hp0Cert_m18_32 = true := by
  unfold hp0Cert_m18_32
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_32_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_32_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_32_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_32_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_32_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_32_110 ?_
  rfl

def hp1Cert_m18_35_84 : List CertTree :=
[(P 0x3230),(B 0x9e5a544b3c3a34 65 (P 0x529d8a886f6b6a615f4d3d) (P 0x529d976d6b666261573d)),(P 0x64635e5d5b57544f4c46454340),(B 0x665c54433a 65 (P 0x5755524c463f3d) (P 0x82806d646357524c483d)),(P 0x5f5e595756545049454342),(P 0x484643423f),(P 0x605d5754514b454340),(B 0x8265625754534a454140 50 (P 0x6b66) (B 0x6642 65 (P 0x525146) (P 0x6b51)))]

theorem checkHp1_m18_35_84 : checkKAll (-18) (101) 35 84 (Nat.land 0x4208901021020204908920000000 (rangeMask 35 84)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 84)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_35_84 = true := by rfl

def hp1Cert_m18_35_92 : List CertTree :=
[(P 0x54),(B 0x8d5c57565445443b39 65 (P 0x554f) (P 0x6b))]

theorem checkHp1_m18_35_92 : checkKAll (-18) (109) 35 92 (Nat.land 0x4208901021020204908920000000 (rangeMask 35 92)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 92)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_35_92 = true := by rfl

def hp1Cert_m18_35_95 : List CertTree :=
[(B 0x575351504d4c4948474644423e3a39 84 (P 0x3f) D),(B 0x625c5a3837342f 84 (B 0x6b66544d434241332a27 47 (P 0x2b) (P 0x5b3a)) D),(B 0x6b66544d4342413f383734332f 47 (P 0x2b) (B 0x6455463a 50 (P 0x392e) (B 0x514c49392e 57 (P 0x35) (B 0 65 D (B 0 72 D (K 0)))))),(B 0x56483b39342f2a2221 84 (B 0x54504f3f27 39 (P 0x5c) (P 0x4d)) D)]

theorem checkHp1_m18_35_95 : checkKAll (-18) (112) 35 95 (Nat.land 0x4208901021020204908920000000 (rangeMask 35 95)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 95)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_35_95 = true := by rfl

def hp1Cert_m18_35_99 : List CertTree :=
[(P 0x5c554d),(B 0x5a2b 47 (P 0x6b5d54514846424037362d) (B 0x4536 72 (P 0x514f48a3a09a877f68624e3c) (B 0xad3c 50 (P 0x6362605d57544f4846424039) (B 0xaca363514f 84 (P 0x5c57524c48464342403a30) (B 0x6b60575246423a 65 (P 0x3f) (P 0x6d4c4843)))))),(B 0x5d54514e4842 72 (P 0x8568636257) (P 0x6f68)),(B 0x665c57544c4845403d3a33 65 (P 0x91826d646056433f) (B 0x9e8f64605243 39 (P 0x4738) (P 0x6134))),(P 0x6d6c5f5e4f4c4a),(P 0x6b6a54524f),(P 0x51),(P 0x6d6c5f5e4f4c4a),(B 0x665c57544c4845403d3a3633 39 (P 0xac9e826562534738) (B 0x34 65 (P 0x9d826f6461605655) (B 0x8f6460433f 72 (P 0x4f) (P 0x5d4f)))),(B 0x564845443d3b 44 (P 0x5f503c) (B 0x4f43 39 (P 0x51504d4c3e) (B 0x4c 47 (P 0x51504e) (B 0 65 (P 0x6b6a55) (B 0 72 (P 0x51504e) (B 0 57 (B 0x6550 77 (B 0x5e57 50 (B 0 84 (P 0x42) (K 0)) (P 0x49)) (P 0x6c5d)) (P 0x6c655f50))))))),(P 0x504d)]

theorem checkHp1_m18_35_99 : checkKAll (-18) (116) 35 99 (Nat.land 0x4208901021020204908920000000 (rangeMask 35 99)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 99)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_35_99 = true := by rfl

def hp1Cert_m18_35_105 : List CertTree :=
[(B 0x4744413e3c32 44 (P 0x54524d4b49) (B 0x42 65 (P 0x8c8a6f) (B 0x5c52 77 (P 0x4a4638) (B 0x5f46 72 (P 0x6c594b) (B 0x514b 99 (P 0x6e6c4d4930) (B 0x93573d30 84 (P 0x3f) D)))))),(B 0x5a4b34302d25 84 (B 0xa95c2a 50 (P 0x5d5754525142403f3d3924) (B 0x5242392e 95 (P 0x5d5754514d49381f) (B 0xa18c8366511f 65 (P 0x57564c3a) (B 0x806b614c 47 (P 0x46) (P 0x3a))))) D),(P 0x54514e4b484642403c),(B 0x9d5d49423d3c3a 65 (P 0x575248) (P 0x575248)),(B 0x665d5c51423c393734302e2d 77 (P 0x544a4631) (B 0xa054463f 65 (P 0x4c4b) (B 0x58579d91816b 57 (P 0x2b) (B 0 72 D (K 0))))),(P 0x4443423d3c3a),(B 0x625c4d42413c3834302d25 50 (P 0x6b55535146433a3924) (B 0x43392e 84 (B 0x8f66b6906b543f 47 D (B 0x4f40 57 (P 0x2b) (B 0 65 D (B 0 72 D (B 0 92 (P 0x22) (K 0)))))) D)),(B 0x2d1c 65 (P 0x8a7a6f5d5b54494842403c3a3621) (B 0x48 92 (P 0x529791565044423c3722) (B 0 95 (B 0xac895c534d42413c3a382f251f 44 D (P 0x665d)) (B 0x2e251f 57 (P 0x8e655f5a595653504a44412b) (B 0x342b 77 (P 0x6c655f4643a6a062534a423c31) (B 0 72 (P 0x6c4f49a6a39d6865625f534b423c) (B 0x423c 47 (P 0x574fa39d97957d6f6a6864544e403a36) (B 0x635d544f403f3a3621 44 (P 0x5a4b494637) (P 0x6c57524b37)))))))))]

theorem checkHp1_m18_35_105 : checkKAll (-18) (122) 35 105 (Nat.land 0x4208901021020204908920000000 (rangeMask 35 105)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 105)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_35_105 = true := by rfl

def hp1Cert_m18_35_110 : List CertTree :=
[(B 0x534f47444140 95 (P 0x4d4c48) (P 0x57985c4d)),(B 0x5a4d3e322a292820 57 (P 0x5352504a4241392c) (B 0x5341 99 (P 0x98615d563321) (B 0x393321 84 (P 0x57544530) D))),(B 0x544f48444342403e3d39 77 (P 0x4c4946) (P 0x5e5b55)),(B 0x554f4c49484442413e3d3a3933322b2a2928 84 (P 0x30) D),(P 0x766f5348464342),(B 0x4c494846444241403e3d3a393733322b2a2928 65 (P 0x615243) (P 0x524334)),(P 0x8a608f57534d48454442413e3d3a3633322b2a2928),(P 0x5d4f4d4443)]

theorem checkHp1_m18_35_110 : checkKAll (-18) (127) 35 110 (Nat.land 0x4208901021020204908920000000 (rangeMask 35 110)) (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (peelOutside (127) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 35) (Nat.shiftLeft 1 110)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_35_110 = true := by rfl

def hp0Cert_m18_35 : List (List CertTree) := [hp1Cert_m18_35_84,hp1Cert_m18_35_92,hp1Cert_m18_35_95,hp1Cert_m18_35_99,hp1Cert_m18_35_105,hp1Cert_m18_35_110]

theorem checkHp0_m18_35 : checkHp0Cert (-18) 0x4208901021020204908920000000 35 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [39,44,47,50,57,65,72,77,84,92,95,99,105,110] hp0Cert_m18_35 = true := by
  unfold hp0Cert_m18_35
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_35_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_35_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_35_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_35_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_35_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_35_110 ?_
  rfl

def hp0Cert_m18_39 : List (List CertTree) :=
[[],[(P 0x58),(P 0x946e6563625f5c5553504d4746403e)],[(B 0x605a5351504d4c49474644423e 84 (P 0x48) D),(B 0xa3918d65625f5c5a56504d47403e3b3a3837342e2b 65 (P 0x55) (B 0x6b 44 (P 0x52) (B 0 47 (B 0 50 (B 0 72 D (B 0 84 (X 0 LeafCert.inExtraK0) D)) (P 0x5e)) (P 0x55))))],[(P 0x5d)],[(B 0x5c938f605d5a4b47464442413f3e 47 (P 0x36) (B 0 65 (P 0x5652) (B 0 77 (P 0x4a38) (B 0 72 (P 0x54) (B 0 84 (P 0x48) (B 0 99 (P 0x34) D)))))),(P 0x584d4b49474644),(B 0x8f624d4c4b49474644423f3e3d3c 84 (P 0x5b) D),(P 0x524d)],[(P 0x58524d4b47),(B 0x544e47 44 (P 0x4d4b) (P 0x8d5d)),(P 0x4d),(B 0x95916d65635f5d534c4744413e3d 44 (P 0x60) (P 0x3f)),(B 0x95916d65635f5d534c4744413e3d 44 (P 0x5b) (P 0x3f)),(B 0x4744413e38342e2b29 72 (P 0x5c5b5554534e3a) (B 0x3a 44 (P 0x52422d) (B 0 50 (B 0x5b4d4c3d 84 (B 0 65 (P 0x5133) (X 0x5e55 LeafCert.inExtraK0)) (P 0x55a98d6242)) (B 0 84 (P 0x6664625c554d4c42) D)))),(P 0x4d),(P 0x58524d4b47)]]

theorem checkHp0_m18_39 : checkHp0Cert (-18) 0x4208901021020204908920000000 39 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [44,47,50,57,65,72,77,84,92,95,99,105,110] hp0Cert_m18_39 = true := by rfl

def hp1Cert_m18_44_84 : List CertTree :=
[(B 0x856f6b5d5a574b453c37 72 (P 0x62605855483f) (P 0x6866636260484642)),(B 0x665a483a393433 72 (P 0x6f6e6c6862544e463c36) (B 0x6f6c60545146423c36 65 (P 0x55523f) (P 0x6a655b58524c3d))),(P 0x444342403c3a),(P 0x6e6b5f5b5a585756554c4b49483f),(P 0x9e826a655f948d877f6c686664625a54433c3a),(P 0x63615b5a585453524c4b4a413d3c)]

theorem checkHp1_m18_44_84 : checkKAll (-18) (110) 44 84 (Nat.land 0x4208901021020204908920000000 (rangeMask 44 84)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 84)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_44_84 = true := by rfl

def hp1Cert_m18_44_92 : List CertTree :=
[(B 0x6f6156342d 84 (P 0x45423027) D),(B 0x5a392b2a28 84 (P 0x54533027) D)]

theorem checkHp1_m18_44_92 : checkKAll (-18) (118) 44 92 (Nat.land 0x4208901021020204908920000000 (rangeMask 44 92)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 92)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_44_92 = true := by rfl

def hp1Cert_m18_44_95 : List CertTree :=
[(B 0x6b62615d5c53463d3a372f2d 84 (P 0x504d4948413c38333027) D),(B 0x625c39382f 84 (P 0x9e9d6b665a4d48474133302a) D),(P 0x5da99e9b896b665a504d4b494743413c3833302f),(B 0x625c5a532f 84 (P 0x3633302a27) D)]

theorem checkHp1_m18_44_95 : checkKAll (-18) (121) 44 95 (Nat.land 0x4208901021020204908920000000 (rangeMask 44 95)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 95)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 95)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_44_95 = true := by rfl

def hp1Cert_m18_44_99 : List CertTree :=
[(B 0x5d5a5754514b4846403c39 50 (P 0x686352493d) (P 0x3a)),(B 0x5a57514b46453d3c 84 (P 0x65605d5b4f42) (B 0x604c43 65 (P 0x4948) (B 0x6652 77 (P 0x5349) (B 0x49 57 (P 0x5d5941) (P 0x7d6a65))))),(P 0x6e6b6661605a5652514c4b),(P 0x50),(P 0x545352514c4b4a),(P 0x5d5c5b5a57514b484645),(B 0x605c5a514d4b45413c 50 (P 0x64575250433d39) (P 0x665250433d39))]

theorem checkHp1_m18_44_99 : checkKAll (-18) (125) 44 99 (Nat.land 0x4208901021020204908920000000 (rangeMask 44 99)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 99)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_44_99 = true := by rfl

def hp1Cert_m18_44_105 : List CertTree :=
[(B 0x5a4b453025 99 (B 0x9d6c685754514e424036343327 50 (P 0x604c492b) (P 0x5d5c4f4c3d)) (B 0x3734 84 (B 0x6f6b574836 95 (P 0x5d5b504d4641382f) (B 0x5d9a978e68615b4d28 50 (P 0x24) (P 0x5f43))) D)),(B 0x9d97635a574f4b46423f 84 (P 0x6e6651) D),(P 0x655f),(P 0x9a8e83806f6b615b5a4d4b423734),(B 0x6b5a4d4b423734 50 (P 0x525139) (P 0x9a5f5d575148433d)),(B 0x8f625c5a4d4b42413837302f2d 65 (P 0x8e6b58534c46) (B 0x60948e8d8364613d 50 (P 0x43) (B 0 84 (P 0x48) D))),(B 0x978f635d5a574f4b4643423f 77 (P 0x5e) (P 0x8e6e))]

theorem checkHp1_m18_44_105 : checkKAll (-18) (131) 44 105 (Nat.land 0x4208901021020204908920000000 (rangeMask 44 105)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 105)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_44_105 = true := by rfl

def hp1Cert_m18_44_110 : List CertTree :=
[(B 0x4e4d413e3c37322a2820 50 (P 0x524f4c25) (P 0x5b524f22)),(B 0x5c5a4d4b4643413e3c3a3432 84 (P 0x5e5242) (B 0x6b 99 (P 0x525133) D)),(P 0x6b645f5c5553504d4b46413e3c3534332e2a),(P 0x615c5b5a55524d4c4b4643413e),(P 0x504c4b4643),(B 0x5b4f4d4b4643413e3d3c3a3733322e 65 (P 0x6a) (P 0x52)),(P 0x6b605a514d4b4643413e3c3a34),(B 0x5c5a4d4b4644 57 (P 0x5d59) (P 0x53))]

theorem checkHp1_m18_44_110 : checkKAll (-18) (136) 44 110 (Nat.land 0x4208901021020204908920000000 (rangeMask 44 110)) (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (peelOutside (136) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 44) (Nat.shiftLeft 1 110)) (-18))))) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) hp1Cert_m18_44_110 = true := by rfl

def hp0Cert_m18_44 : List (List CertTree) := [hp1Cert_m18_44_84,hp1Cert_m18_44_92,hp1Cert_m18_44_95,hp1Cert_m18_44_99,hp1Cert_m18_44_105,hp1Cert_m18_44_110]

theorem checkHp0_m18_44 : checkHp0Cert (-18) 0x4208901021020204908920000000 44 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [47,50,57,65,72,77,84,92,95,99,105,110] hp0Cert_m18_44 = true := by
  unfold hp0Cert_m18_44
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_44_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_44_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_44_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_44_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_44_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m18_44_110 ?_
  rfl

def hp0Cert_m18_47 : List (List CertTree) :=
[[(P 0x5251),(P 0x59585755534f4e4c4a494846454443),(X 0x635d5b58575553514f4c4b4948 LeafCert.inExtraK0),(P 0x6f6b635b5755534e48)],[(B 0x946f63615e5654524f4843403b392d2825 84 (P 0x333227) D),(P 0x5c5b5756514f4e48454440)],[(B 0x856f6d60b591826863625453524846403d3a39342f2e2d2825 84 (P 0x332a) D),(P 0x6a65565554),(B 0x6b6665615755504e4d4c4645413f3a38 50 (P 0x39) (B 0x3d 72 (X 0x53 LeafCert.inExtraK0) (K 0x5351))),(B 0x856d635e4f40aa9b6f68626156545352463d3a342f2e2d2825 84 (P 0x33) D)],[(B 0x6657545242403d39362e2d27 84 (P 0x5b513330) (B 0x6b5e5c5b3430 95 (P 0x5025) (B 0x6f 92 (P 0x564f4c28) (P 0x5d554628)))),(P 0x816d6b66635a57565453514f4e4c4a48444240393635342d),(P 0x5b5554513c),(P 0x585755544e4948464241403f3d39),(B 0x906e6d66635e5c5b57514f4e4c484542403d393634 72 (P 0x3c3a) (P 0x643a)),(P 0x847d6f6b6657564e48423d3936342d),(P 0x66615d575554504e4c49484642413f)],[(P 0x6c63605d5a5452514e4b464543403c),(P 0x353330),(P 0x9a8b7c6c6b605c5a574e4b4945433c37),(P 0x3b373330),(P 0x5552514c4b494543403c38373330),(P 0x5a5752514f4e)],[(P 0x5e584f4e4d),(P 0x6c65564f4e4d4945),(B 0x6e625f5d4f4d46 84 (B 0x6f45 77 (P 0x49) (X 0 LeafCert.inExtraK0)) D),(P 0x504f4e46),(B 0x5d5857524e4d464241403f3e3d37 72 (P 0x44) (P 0x5f5551))]]

theorem checkHp0_m18_47 : checkHp0Cert (-18) 0x4208901021020204908920000000 47 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [50,57,65,72,77,84,92,95,99,105,110] hp0Cert_m18_47 = true := by rfl

def hp0Cert_m18_50 : List (List CertTree) :=
[[(P 0x665f5e5b565251504f4c4a),(P 0x569d918f8e7c6f6b6663615b57554d4c4842),(B 0x87806c686664625451 57 D (B 0 65 D (X 0 LeafCert.inExtraK0))),(B 0x6d6c6a66656362524f4c4a 65 (P 0x51) (P 0x5d51))],[(B 0x65635e5753524c4843403b393735 84 (B 0x5133 65 D (P 0x60)) D),(P 0x655e5c565453524c484443)],[(P 0x6357555251),(B 0x6b66555251504f4d494742413d39383736 72 (B 0x53 65 D (X 0 LeafCert.inExtraK0)) (P 0x5453)),(B 0x524637b0ac9d6a625e5b5756534f484039382f2e 84 (P 0x36) D)],[(B 0x82655753524f4c4543403d39373432302e 77 (B 0x6c41 72 (B 0x5f5d504e 65 (P 0x49) (B 0 84 (K 0) (P 0x33))) (P 0x5d503f)) (P 0x665f5c5041)),(P 0x9a948f826f6b666361605b57524f4d4843423d3934),(P 0xa18d7b7a6e6c6a625d5754524b4543423d),(P 0xa18d7b7a6e6c6a625d5754524b4543423d),(B 0x9e8f82816f6b6663605c5b57524f4d4845433d3934 57 (P 0x6c59) (P 0x6d6c)),(B 0x82655753524f4c4543403d39373432302e 72 (B 0x5f5041 77 D (P 0x5d)) (P 0x665f504e)),(P 0x6664605c57555251504d49464543424138)],[(P 0x58),(P 0x5756514c4b4846),(P 0x504c4b48473f3d3c),(B 0x635d5a514b3f3c3937332e2d 65 (P 0x57524f4c3d34) (B 0x976f60433d34 84 (P 0x3a) (P 0x8a66)))],[(P 0x635953514f4d48464342),(B 0x6862605f4d4c46 77 (P 0x49) (B 0x4f 84 (B 0x48 65 D (X 0 LeafCert.inExtraK0)) D)),(P 0x504c),(B 0x60559a5d5756514d4c454342413e3a393732 72 (P 0x44) (P 0x5f)),(B 0 57 (P 0x5d59) (P 0x53))]]

theorem checkHp0_m18_50 : checkHp0Cert (-18) 0x4208901021020204908920000000 50 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [57,65,72,77,84,92,95,99,105,110] hp0Cert_m18_50 = true := by rfl

def hp0Cert_m18_57 : List (List CertTree) :=
[[(P 0x65),(P 0x66)],[(P 0x9a9190827c6e6c65635d5954534e4c4b4a41403d3b),(P 0x46a191816e6d6c65635d595453504c4b4a41403d3b),(P 0x65605e5b5942403f3d3b)],[(P 0x605c59),(P 0x66),(P 0x6c6b65625c5b5a5953504d4c4a403d)],[(P 0x655e5956534d4c4a4844403937363534),(P 0x5e59),(P 0x5e59),(B 0x655e5957534c4a4845403937363534 65 (B 0x6633 84 (B 0x6b5c5142 72 (B 0 77 (P 0x3f) (K 0)) (P 0x3a)) (P 0x604d42)) (P 0x66514e494233))],[],[(P 0x514f4d4a),(P 0x6f655f5d595553504f4d4a4941403e3d),(P 0x6156555352504f4d4c4b4a4941403f3e),(P 0x625d59565553504f4d4c4a4941403e3d),(P 0x575653524d),(P 0x4b4a3330)]]

theorem checkHp0_m18_57 : checkHp0Cert (-18) 0x4208901021020204908920000000 57 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [65,72,77,84,92,95,99,105,110] hp0Cert_m18_57 = true := by rfl

def hp0Cert_m18_65 : List (List CertTree) :=
[[(P 0x6361605f5d5b4d4c4b494846454342413d),(P 0x6361605f5d5b4d4c4b494846454342413d)],[(B 0x6d6c66615b5756524f48 84 (P 0x5c5145) D),(P 0x65615c5b57565352)],[(B 0x6b6a896f6865635c55535251484644 84 (P 0x45) D),(P 0x66605f5e585755535251504d4c47464541),(P 0x4ca6a39c908e766f6e625c5b5a56534f49484038)],[(P 0x66656362615f525150413d3b),(B 0x6f6e6c6662605d555452514b4840 72 (P 0x53) (P 0x53)),(P 0x6e6d6664635d5c5b5752514643),(P 0x66615f5e5b565251504e4c48443d3b),(P 0x6662605d5c5855525150)],[(P 0x413c),(P 0x6e6b6a5c5b5a5857524c4b4948),(P 0x514c4b494342),(P 0x605b5a)],[(B 0x62595852514d46 77 (B 0x63555449 84 (B 0 99 D (X 0 LeafCert.inExtraK0)) (P 0x50)) (P 0x635c5549)),(B 0x6d6358555352514d 84 (P 0x50) D),(P 0x5f5d585352514d),(P 0x5c58)]]

theorem checkHp0_m18_65 : checkHp0Cert (-18) 0x4208901021020204908920000000 65 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [72,77,84,92,95,99,105,110] hp0Cert_m18_65 = true := by rfl

def hp0Cert_m18_72 : List (List CertTree) :=
[[(P 0x4b48464544434241)],[(P 0x68534f4a49464441),(P 0x5c59544f)],[(X 0x64615f575553514f4d LeafCert.inExtraK0),(P 0x8e857c7a6f6c6b63615f5e5c5a595553494641403d)],[(P 0x686660),(P 0x6662),(P 0x6e66605d5c595857)],[(B 0x6e605f5c59585452504f4c 77 (P 0x5a55) (B 0x55 95 D (X 0 LeafCert.inExtraK0))),(B 0x635f59585251 84 (P 0x5c50) (P 0x6b5550))]]

theorem checkHp0_m18_72 : checkHp0Cert (-18) 0x4208901021020204908920000000 72 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [77,84,92,95,99,105,110] hp0Cert_m18_72 = true := by rfl

def hp0Cert_m18_77 : List (List CertTree) :=
[[],[(P 0x665145)],[(P 0x6665),(P 0x6665)],[(P 0x6261605f5e5a5857555451504d49),(P 0x6660)],[(P 0x635e5d575554524c4b49)]]

theorem checkHp0_m18_77 : checkHp0Cert (-18) 0x4208901021020204908920000000 77 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [84,92,95,99,105,110] hp0Cert_m18_77 = true := by rfl

def hp0Cert_m18_84 : List (List CertTree) :=
[[],[(P 0x605e565553524e4d4c)],[(K 0x6561605f5b5a585751)],[(P 0x65)]]

theorem checkHp0_m18_84 : checkHp0Cert (-18) 0x4208901021020204908920000000 84 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [92,95,99,105,110] hp0Cert_m18_84 = true := by rfl

def hp0Cert_m18_92 : List (List CertTree) :=
[[(P 0x50)],[]]

theorem checkHp0_m18_92 : checkHp0Cert (-18) 0x4208901021020204908920000000 92 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [95,99,105,110] hp0Cert_m18_92 = true := by rfl

def hp0Cert_m18_95 : List (List CertTree) :=
[[],[(P 0x6e)],[]]

theorem checkHp0_m18_95 : checkHp0Cert (-18) 0x4208901021020204908920000000 95 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [99,105,110] hp0Cert_m18_95 = true := by rfl

def hp0Cert_m18_99 : List (List CertTree) :=
[[(P 0x59)]]

theorem checkHp0_m18_99 : checkHp0Cert (-18) 0x4208901021020204908920000000 99 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [105,110] hp0Cert_m18_99 = true := by rfl

def hp0Cert_m18_105 : List (List CertTree) :=
[]

theorem checkHp0_m18_105 : checkHp0Cert (-18) 0x4208901021020204908920000000 105 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [110] hp0Cert_m18_105 = true := by rfl

def hp0Cert_m18_110 : List (List CertTree) :=
[]

theorem checkHp0_m18_110 : checkHp0Cert (-18) 0x4208901021020204908920000000 110 (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) [] hp0Cert_m18_110 = true := by rfl

def treeCert_m18 : List (List (List CertTree)) := [hp0Cert_m18_29,hp0Cert_m18_32,hp0Cert_m18_35,hp0Cert_m18_39,hp0Cert_m18_44,hp0Cert_m18_47,hp0Cert_m18_50,hp0Cert_m18_57,hp0Cert_m18_65,hp0Cert_m18_72,hp0Cert_m18_77,hp0Cert_m18_84,hp0Cert_m18_92,hp0Cert_m18_95,hp0Cert_m18_99,hp0Cert_m18_105,hp0Cert_m18_110]

theorem checkTree_m18 : checkForSCert (-18) (inExtraK0 (-18)) (inExtra (-18)) (inLoss (-18)) treeCert_m18 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-18 : Int))) = 0x4208901021020204908920000000 := by rfl
  have hA : (Nat.land 0x4208901021020204908920000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x4208901021020204908920000000 = [29,32,35,39,44,47,50,57,65,72,77,84,92,95,99,105,110] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m18
  refine checkForSCertLoop_cons checkHp0_m18_29 ?_
  refine checkForSCertLoop_cons checkHp0_m18_32 ?_
  refine checkForSCertLoop_cons checkHp0_m18_35 ?_
  refine checkForSCertLoop_cons checkHp0_m18_39 ?_
  refine checkForSCertLoop_cons checkHp0_m18_44 ?_
  refine checkForSCertLoop_cons checkHp0_m18_47 ?_
  refine checkForSCertLoop_cons checkHp0_m18_50 ?_
  refine checkForSCertLoop_cons checkHp0_m18_57 ?_
  refine checkForSCertLoop_cons checkHp0_m18_65 ?_
  refine checkForSCertLoop_cons checkHp0_m18_72 ?_
  refine checkForSCertLoop_cons checkHp0_m18_77 ?_
  refine checkForSCertLoop_cons checkHp0_m18_84 ?_
  refine checkForSCertLoop_cons checkHp0_m18_92 ?_
  refine checkForSCertLoop_cons checkHp0_m18_95 ?_
  refine checkForSCertLoop_cons checkHp0_m18_99 ?_
  refine checkForSCertLoop_cons checkHp0_m18_105 ?_
  refine checkForSCertLoop_cons checkHp0_m18_110 ?_
  rfl

def hp0Cert_m16_21 : List (List CertTree) :=
[[],[(P 0x64615a575452)],[(P 0x61605e5b)],[(P 0x645e5a5452),(P 0x5b),(P 0x615e55),(P 0x6a64615e5b554f)],[(P 0x5b5a524f4c),(P 0x5b5a4f4c),(P 0x615e5b57524f4846)],[(P 0x615e5b5855524f4e4c49433f3d3c),(P 0x5e5a58554f4e4c494543),(P 0x544f4c49),(P 0x57554f4e494543),(P 0x5855524f4c4b494843)],[(P 0x524e4c48),(B 0x966761575248433d 60 (P 0x5b4e) (P 0x605d5b4b)),(P 0x524c48),(P 0x4c),(P 0x524c48),(B 0x57524f4c4846433937 30 D (B 0 60 (P 0x4e) (B 0 42 (P 0x5d5b514b) D))),(P 0x524e4c48)],[(B 0xb56d665e55524f4c4946433d3a373431302e27221f 87 D (P 0x85643624)),(P 0x756f614c4946433f3d3a373634),(B 0x60524f4c49433d3a373634 42 (P 0x6f6d635a51) (P 0x6664635a51)),(P 0x49483f3d),(P 0x4f4c4943),(B 0x614c4946433f3a373634 51 (P 0x514f3c) (P 0x84706d4f3c)),(P 0x6d6a645e5b55524f4c494643403d3a363431302e),(B 0x4c9c6657524843423d3c393734 30 (B 0x3f 87 (P 0x45) (P 0x4e)) (P 0x553f))]]

theorem checkHp0_m16_21 : checkHp0Cert (-16) 0x41008200041008040040200000 21 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [30,42,51,60,66,81,87,96,102] hp0Cert_m16_21 = true := by rfl

def hp0Cert_m16_30 : List (List CertTree) :=
[[],[],[(P 0x6a645d),(P 0x6a64635d5854524e4c)],[(P 0x6663605e5a),(P 0x67645e5a58)],[(P 0x5d5b5755),(B 0x635754514f4e 51 D (P 0x61))],[(B 0x649167615b58554c4946433f3d3a3736 60 (P 0x42) (P 0x604542)),(P 0x6a66635b54514e4b49463f3d),(P 0x6764605552514e4946),(P 0x6a66635b54514e4b49463f3d),(B 0x5e4f4e3f3d3a393731 42 (P 0x7c6c6a6764615b58554c43) (B 0x8e5d5a9d64514b4233 60 (P 0x55) D))],[(B 0x67585246403f3d3a3631302e2b 81 (P 0x514f2d) (B 0x4f4539 66 (P 0x6a6648) (B 0x614c48 60 (P 0x544e423c) (B 0x54423c 51 D (K 0))))),(P 0x6a60554f4e4c484645403f3d3a3936),(P 0x42403f3d),(P 0x51),(B 0x6455524f4e4c484640 60 (B 0x5d 42 (P 0x42) (B 0 51 D (P 0x4b))) (P 0x615d))],[(B 0x9c67524c 51 D (B 0 81 (P 0x4f) (B 0x61 66 (P 0x6a665d5a) (B 0x5d5a 60 (B 0x6354 87 (P 0x45) (X 0 LeafCert.inExtraK0)) (P 0x585554))))),(B 0x5a544e9d5855514f49403f3d3a3736 60 (P 0x46) (P 0x5246)),(P 0x5249),(B 0x5a544e9d5755514f49403f3d3a3736 60 (P 0x46) (P 0x5b46)),(B 0x67493f3a373630 60 (P 0x9c8e6f64605d58514e48) (B 0x9d948d6f6c645d5146423c 81 (B 0x61 51 (B 0 66 (K 0) (P 0x5b)) (P 0x3d)) (P 0x61))),(B 0x403d3a302e2b28 42 (B 0x6752 87 (P 0x4e2d) (B 0x493f 81 (B 0x97615b4c463936 51 (P 0x33) (P 0x514f)) (B 0x39 51 (P 0x4f4e4b4645423c33) (B 0x4b45 60 (B 0 66 (X 0x5aac6a645e584842 LeafCert.inExtraK0) (P 0x96948e886a645e4842)) (P 0x7e6c6a669c96584e3c))))) (B 0x9660525146423c2a 81 (P 0x554b) (B 0 51 (B 0x7061554b 87 D (P 0x3f)) (B 0x87614b 87 (P 0x4e) (B 0x3f 60 (B 0x4e 66 (P 0x5a) (X 0 LeafCert.inExtraK0)) (P 0x644e))))))]]

theorem checkHp0_m16_30 : checkHp0Cert (-16) 0x41008200041008040040200000 30 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [42,51,60,66,81,87,96,102] hp0Cert_m16_30 = true := by rfl

def hp1Cert_m16_42_51 : List CertTree :=
[]

theorem checkHp1_m16_42_51 : checkKAll (-16) (77) 42 51 (Nat.land 0x41008200041008040040200000 (rangeMask 42 51)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 51)) (-16))))) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) hp1Cert_m16_42_51 = true := by rfl

def hp1Cert_m16_42_60 : List CertTree :=
[]

theorem checkHp1_m16_42_60 : checkKAll (-16) (86) 42 60 (Nat.land 0x41008200041008040040200000 (rangeMask 42 60)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 60)) (-16))))) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) hp1Cert_m16_42_60 = true := by rfl

def hp1Cert_m16_42_66 : List CertTree :=
[(P 0x66645e5d5b5a58575552514c494846),(B 0x856f6a5e58524e4c49484643 51 (P 0x4b45) (K 0x82706c6457555445))]

theorem checkHp1_m16_42_66 : checkKAll (-16) (92) 42 66 (Nat.land 0x41008200041008040040200000 (rangeMask 42 66)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 66)) (-16))))) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) hp1Cert_m16_42_66 = true := by rfl

def hp1Cert_m16_42_81 : List CertTree :=
[(B 0x67605149433d373634 60 (P 0x5b5a5857524e48453f) (P 0x968e886f6d6c6a615d5b584f48453c)),(P 0x856c6361605e5b585752514f4c4b4948463f3d),(P 0x60978e8a8887846f6d6c67666157554c494643423d)]

theorem checkHp1_m16_42_81 : checkKAll (-16) (107) 42 81 (Nat.land 0x41008200041008040040200000 (rangeMask 42 81)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 81)) (-16))))) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) hp1Cert_m16_42_81 = true := by rfl

def hp1Cert_m16_42_87 : List CertTree :=
[(B 0x58514e4b464342 66 (P 0x5e5a57524c) (B 0x66615a 60 (P 0x99766d646354) (X 0x64635249 (LeafCert.neither [39,32] [] [39,32] [[(39,1),(47,1),(57,-1),(65,-1),(66,1),(74,1)],[(32,1),(50,-1),(54,1),(59,1),(72,-1),(81,1)]] 0 1 [])))),(B 0x816f6c645d5b58555452514e46 66 D (K 0)),(P 0x6a63605d5a5754514e4b4543423f)]

theorem checkHp1_m16_42_87 : checkKAll (-16) (113) 42 87 (Nat.land 0x41008200041008040040200000 (rangeMask 42 87)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 87)) (-16))))) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) hp1Cert_m16_42_87 = true := by rfl

def hp1Cert_m16_42_96 : List CertTree :=
[(B 0x6766514c48403d393734332e2a28 60 (B 0x906c58544b494230 81 (B 0x46 66 D (P 0x4f)) (P 0x5a46)) (P 0x8e706c6a64615d5b58524942)),(B 0x604e4c463d 51 (P 0x635d5a5854514b) (B 0x645e5d5852514b4940 66 (P 0x5a4f4842) (P 0x70634f4842))),(B 0x706c5a5299675e4f4c4846423d3937 51 (P 0x5554) (P 0x5855544b)),(B 0x674c463d 51 (B 0x6691886a6454524b40 60 (P 0x5b49) (P 0x5849)) (B 0x525140 66 (P 0x5855544f4b48) (P 0x6663615a57544f48))),(B 0x8a6652514e4c48403f3d393734332e2a28 60 (B 0x5497605d42 66 (P 0x55) (B 0x63 81 (P 0x46) (X 0 LeafCert.inExtraK0))) (P 0x645b544b494230))]

theorem checkHp1_m16_42_96 : checkKAll (-16) (122) 42 96 (Nat.land 0x41008200041008040040200000 (rangeMask 42 96)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 96)) (-16))))) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) hp1Cert_m16_42_96 = true := by rfl

def hp1Cert_m16_42_102 : List CertTree :=
[(B 0x433f3c3433 81 (P 0x48463d) (B 0x46 66 (B 0x5aa0979694706d6661574f 60 (P 0x5452) (P 0x3a)) (B 0x66615a4c4b 60 (B 0xa0905e5d544e453a 87 (P 0x4937) (P 0x4937)) (P 0x876f6d6354524e49453a)))),(B 0x605d5b5852514e4946433c3a373431 66 (P 0x4036) (B 0x6c615e544c4b42 81 D (K 0))),(K 0x7066615e5a57524e4c4b494643403f3c3a37),(B 0x6f5b57514e4c49484645433f3d3c3a3734 66 D (K 0x5e4b36)),(B 0x5da09d9760514e46433f 66 (P 0x40) (B 0x4c 81 (P 0x3d) (B 0 60 (K 0x585554523a) (K 0x6f6458523a)))),(B 0x6749463a3734312e2a2825 51 (P 0x5427) (B 0x524f 81 (P 0x6664638d8a876d614c39) (B 0x6139 87 (P 0x54514e2d) (B 0x5145 60 (B 0x605830 66 (P 0x645e5a4c483c36) (P 0x5e544e48423c36)) (B 0x9664604e3c30 66 (X 0x5e4836 LeafCert.inExtraK0) (K 0x544836))))))]

theorem checkHp1_m16_42_102 : checkKAll (-16) (128) 42 102 (Nat.land 0x41008200041008040040200000 (rangeMask 42 102)) (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 42) (Nat.shiftLeft 1 102)) (-16))))) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) hp1Cert_m16_42_102 = true := by rfl

def hp0Cert_m16_42 : List (List CertTree) := [hp1Cert_m16_42_51,hp1Cert_m16_42_60,hp1Cert_m16_42_66,hp1Cert_m16_42_81,hp1Cert_m16_42_87,hp1Cert_m16_42_96,hp1Cert_m16_42_102]

theorem checkHp0_m16_42 : checkHp0Cert (-16) 0x41008200041008040040200000 42 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [51,60,66,81,87,96,102] hp0Cert_m16_42 = true := by
  unfold hp0Cert_m16_42
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m16_42_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m16_42_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m16_42_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m16_42_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m16_42_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m16_42_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m16_42_102 ?_
  rfl

def hp0Cert_m16_51 : List (List CertTree) :=
[[],[(P 0x8775706f6c6a646361605e5d5a52514f4e4c4b4846)],[(B 0x6a5a9d936c605d58524e48403d 66 (P 0x615e5b574c4b) (P 0x64635e5b5755544c))],[(B 0x8e856f6c616058524e4c4946403f3d373331 66 (P 0x55514f36) (P 0x66635b5a514f4b45)),(B 0xaf6160524e4c46403f3d3937312e 60 (P 0x8e88856f6c6a645b58494830) D)],[(B 0x635a93908e6f6c66605d584b494845403c39 81 D (B 0x46 66 D (K 0))),(B 0x8d84666048423d39 60 (P 0x46403f37) D),(B 0x4f40ab9c665e55524c48423d39 60 (P 0x3f) D)],[(B 0x524e3c3a33 81 (P 0x6c5a559c99846d666057483d) (B 0x3d 87 (P 0xa297856f6d6c6660585145) (B 0x9d6f6c5849 66 (P 0x4f4c4b424037) (K 0x6a645e5b55544c4b4240)))),(P 0x66635e5b5a5554524e4c4b494542),(P 0x9388846f6057524e494846453f),(P 0x6d63605b5a5554524e4c4b494542),(B 0x66604b45423f393330 87 (B 0x55a2846f6d5a544e 60 (P 0x31) (P 0x645d)) (B 0 60 (B 0x908e887e6f6d6c5d584e493a 81 D (B 0x46 66 D (K 0))) (B 0x8d88846d64615d524e493a31 81 D (B 0x70 66 D (K 0)))))]]

theorem checkHp0_m16_51 : checkHp0Cert (-16) 0x41008200041008040040200000 51 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [60,66,81,87,96,102] hp0Cert_m16_51 = true := by rfl

def hp0Cert_m16_60 : List (List CertTree) :=
[[],[(P 0x706d6c6a6463615d5857544f4e4c)],[(P 0x6d6c6a6463615e5d585754514f4b494645),(P 0x6d6c6a6463615e5d58555451484645)],[(P 0x64615e5b),(K 0x6a605e5d5b585452514f4e4c4b4948),(B 0x61996f6d6c665d5a585554524b4845403c3a39 81 (P 0x3d) (P 0x635b46))],[(B 0x8e645e584f4e4c494642403d3c3a37 87 (B 0x635d5a55 81 (P 0x61) (X 0 LeafCert.inExtraK0)) (P 0x6c6a63605d55)),(B 0x7e6f6c605d584e 66 (P 0x544c) (B 0x8d63614c 81 D (X 0 (LeafCert.neither [81,50] [(39,[(-48,1)])] [81,50] [[(39,1),(65,1),(66,1),(81,1),(92,1),(107,1)],[(39,-1),(50,1),(54,1),(65,-1),(66,-1),(77,1),(96,1),(107,-1)]] 0x1100220000044000000000000 1 [(-48,3)])))),(B 0x66604e423c3a37 87 (P 0x6d6c64635d5a585554524540) (B 0x8e886f64615d5855524f4940 81 (K 0x4c46) (K 0x4c46)))]]

theorem checkHp0_m16_60 : checkHp0Cert (-16) 0x41008200041008040040200000 60 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [66,81,87,96,102] hp0Cert_m16_60 = true := by rfl

def hp0Cert_m16_66 : List (List CertTree) :=
[[(P 0x615e5d),(P 0x615e5d),(P 0x64605e5d5b)]]

theorem checkHp0_m16_66 : checkHp0Cert (-16) 0x41008200041008040040200000 66 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [81,87,96,102] hp0Cert_m16_66 = true := by rfl

def hp0Cert_m16_81 : List (List CertTree) :=
[[(P 0x646361605e5d5a5552514f4e),(K 0x6361605e5d5b5a5552514f4e)]]

theorem checkHp0_m16_81 : checkHp0Cert (-16) 0x41008200041008040040200000 81 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [87,96,102] hp0Cert_m16_81 = true := by rfl

def hp0Cert_m16_87 : List (List CertTree) :=
[[(P 0x817e78706f6d605e5d5754)]]

theorem checkHp0_m16_87 : checkHp0Cert (-16) 0x41008200041008040040200000 87 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [96,102] hp0Cert_m16_87 = true := by rfl

def hp0Cert_m16_96 : List (List CertTree) :=
[[]]

theorem checkHp0_m16_96 : checkHp0Cert (-16) 0x41008200041008040040200000 96 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [102] hp0Cert_m16_96 = true := by rfl

def hp0Cert_m16_102 : List (List CertTree) :=
[]

theorem checkHp0_m16_102 : checkHp0Cert (-16) 0x41008200041008040040200000 102 (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) [] hp0Cert_m16_102 = true := by rfl

def treeCert_m16 : List (List (List CertTree)) := [hp0Cert_m16_21,hp0Cert_m16_30,hp0Cert_m16_42,hp0Cert_m16_51,hp0Cert_m16_60,hp0Cert_m16_66,hp0Cert_m16_81,hp0Cert_m16_87,hp0Cert_m16_96,hp0Cert_m16_102]

theorem checkTree_m16 : checkForSCert (-16) (inExtraK0 (-16)) (inExtra (-16)) (inLoss (-16)) treeCert_m16 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-16 : Int))) = 0x41008200041008040040200000 := by rfl
  have hA : (Nat.land 0x41008200041008040040200000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x41008200041008040040200000 = [21,30,42,51,60,66,81,87,96,102] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m16
  refine checkForSCertLoop_cons checkHp0_m16_21 ?_
  refine checkForSCertLoop_cons checkHp0_m16_30 ?_
  refine checkForSCertLoop_cons checkHp0_m16_42 ?_
  refine checkForSCertLoop_cons checkHp0_m16_51 ?_
  refine checkForSCertLoop_cons checkHp0_m16_60 ?_
  refine checkForSCertLoop_cons checkHp0_m16_66 ?_
  refine checkForSCertLoop_cons checkHp0_m16_81 ?_
  refine checkForSCertLoop_cons checkHp0_m16_87 ?_
  refine checkForSCertLoop_cons checkHp0_m16_96 ?_
  refine checkForSCertLoop_cons checkHp0_m16_102 ?_
  rfl

def hp1Cert_m15_17_102 : List CertTree :=
[(P 0x544e4b48454342403f3c),(B 0x604e46454240 47 D (B 0 72 D (B 0x51 74 (P 0x6c) (P 0x5b)))),(B 0x5a5748 50 (P 0x52) (B 0x69 59 (P 0x5d) (P 0x5b))),(P 0x6253504d45424140),(B 0x4840 26 (P 0x43423c) (B 0x4b42 50 (P 0x6e69615a) (P 0x615a)))]

theorem checkHp1_m15_17_102 : checkKAll (-15) (104) 17 102 (Nat.land 0x100484190c305060844900124020000 (rangeMask 17 102)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 102)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_17_102 = true := by rfl

def hp1Cert_m15_17_107 : List CertTree :=
[(P 0x5650474441403d363534)]

theorem checkHp1_m15_17_107 : checkKAll (-15) (109) 17 107 (Nat.land 0x100484190c305060844900124020000 (rangeMask 17 107)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (peelOutside (109) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 107)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_17_107 = true := by rfl

def hp1Cert_m15_17_110 : List CertTree :=
[(P 0x534d44413e3a36),(B 0x4d44413e322a29 102 (P 0x56423633312d) D)]

theorem checkHp1_m15_17_110 : checkKAll (-15) (112) 17 110 (Nat.land 0x100484190c305060844900124020000 (rangeMask 17 110)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 110)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_17_110 = true := by rfl

def t_m15_17_120_0 : CertTree := (B 0x2a251b16 102 (B 0xaf484543423c393331302e2d18 96 (B 0x5a37 50 D (P 0x52)) (P 0x4b37)) (B 0x33 107 (B 0xa3a29f474339343113 44 (P 0x4e) (B 0 47 (P 0x5142) (B 0 50 D (B 0 86 (P 0x7a6b) (P 0x524f))))) (B 0 92 (B 0x4339343122 110 (P 0x3e3d2e) (B 0xa3503a37 54 (P 0x6e65) (P 0x6f65))) (B 0 29 (B 0x433f3931302d2b 110 (P 0x62403d3a37342e29) (B 0x3a2e 47 (P 0x5248453d3c) (B 0 95 (P 0x4d403d3734) (B 0xaf3d 87 (P 0x48453c) (B 0x51 50 (P 0x483c) (B 0 96 (P 0x45403c) (B 0x3c37 59 D (P 0x61)))))))) (B 0x1c 95 (B 0xc45c534d41382e10 86 (P 0x403d3a37313028) (B 0x6231 59 (P 0x433a3421) (B 0x43 54 (P 0x3d34302b) (B 0x49 87 (P 0x514e4230) (B 0x716130 72 (P 0x56514e) (P 0x5d4e)))))) (B 0x1f 110 (B 0x4d443e322910 54 (P 0x59565343403d3735) (B 0x53 74 (P 0x6c613a) (B 0x34 66 (P 0xa789716b625c57412d) (B 0x41 96 (P 0x625f5a483c392d1e) (B 0x3c1e 87 (P 0x56514e42) (P 0x816c)))))) (B 0x10 86 (P 0x46433a3934302ebba3594a4131) (B 0x3128 54 (P 0x6f6e5f595350403a2b) (B 0x2b 59 (P 0x3cb6b5b36c5d433a393421) (B 0x43 80 (B 0x8271a3625c472e 81 (P 0x46371e) (B 0x64462d 44 (P 0x91704e) (P 0x21))) (B 0x2e 66 (B 0xaca9a79a5a57502d 50 D (P 0x699b8566)) (B 0 74 (B 0xafa985826c6865624d 87 (P 0x514e4230) (B 0x30 72 (P 0x6b5d51) (P 0xa45d))) (B 0x34 47 (P 0x58bfaca99a6d68514239) (B 0x24 81 (P 0xb6a18b6f665a574b483c371e) (B 0x5e2d 44 (P 0x9180665d544e453c21) (B 0x523a3921 87 (B 0x5149453c30 50 (P 0x3d) (P 0x69)) (P 0x666461514e4930)))))))))))))))))
theorem ct_m15_17_120_0 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 26 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_0 = true := by rfl
def t_m15_17_120_1 : CertTree := (B 0x3f3a393433302e2d 96 (P 0x9e54514e4b483c) (B 0x3c37 81 (P 0x9e95574b) (B 0x4b 59 (P 0x9e8f6c4e) (B 0x4e 47 (P 0x3d) (B 0 50 (P 0x45) (B 0 87 (P 0x4540) (B 0x45 80 (P 0x635c) (P 0x58))))))))
theorem ct_m15_17_120_1 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 29 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_1 = true := by rfl
def t_m15_17_120_2 : CertTree := (B 0x4e3331302a25 47 (P 0x3d3c) (B 0x3924 86 (P 0x4a4128) (B 0x6028 54 (P 0x91868070a9655f5953442b) (B 0x2b 74 (P 0x685d4d3f) (B 0x3f34 50 (P 0xa16d67) (P 0xa19167))))))
theorem ct_m15_17_120_2 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 44 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_2 = true := by rfl
def t_m15_17_120_3 : CertTree := (B 0xa3a1926860573a3933312a25 81 (B 0x5a372d 54 (P 0x2b) (P 0x8b75716648)) (P 0x4f4e2d))
theorem ct_m15_17_120_3 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 47 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_3 = true := by rfl
def t_m15_17_120_4 : CertTree := (B 0 81 (P 0x42) (B 0x695b 54 (P 0x5d44) (P 0x6540)))
theorem ct_m15_17_120_4 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 50 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_4 = true := by rfl
def t_m15_17_120_5 : CertTree := (P 0x50443a393331)
theorem ct_m15_17_120_5 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 54 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_5 = true := by rfl
def t_m15_17_120_6 : CertTree := (P 0x433a39343331)
theorem ct_m15_17_120_6 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 59 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_6 = true := by rfl
private abbrev v_m15_17_120_7 := verifyTree (-15) (122) 17 120 49 false (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) 
def t_m15_17_120_7 : CertTree := (P 0x6d6b645551503a)
theorem ct_m15_17_120_7 : v_m15_17_120_7 26 0x1000000000000040000000000020000 0x1000000008001060004000000020000 0x200001108001020a44000844000020 0x200001108001000044000844000020 [(0x200000000000000040000000000020,0),(0x1000004000000000000,0),(0x8000000000000800000000,0),(0x100000000000000040000000,0),(0x1000000000000000004000000,0)] t_m15_17_120_7 = true :=
  verifyTree_P (Pr1 := 0x1000000000000040000000000020000) (Pc1 := 0x1000000008001060004000000020000) (rem1 := 0x200001108001020a44000844000020) (m1 := 0x200001108001000044000844000020) (c1 := [(0x200000000000000040000000000020,0),(0x1000004000000000000,0),(0x8000000000000800000000,0),(0x100000000000000040000000,0),(0x1000000000000000004000000,0)]) (m2 := 0) (c2 := []) rfl rfl
theorem ct_m15_17_120_7_k : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 66 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_17_120_7 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000000000000040000000000020000) (Pc2 := 0x1000000008001060004000000020000) (r2 := 0x30480190c325820a44908964204820) (m2 := 0) (c2 := []) (r3 := 0x200001108001020a44000844000020) (m3 := 0x200001108001000044000844000020) (c3 := [(0x200000000000000040000000000020,0),(0x1000004000000000000,0),(0x8000000000000800000000,0),(0x100000000000000040000000,0),(0x1000000000000000004000000,0)]) rfl rfl rfl ct_m15_17_120_7
def t_m15_17_120_8 : CertTree := (P 0x3f3a39)
theorem ct_m15_17_120_8 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 74 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_8 = true := by rfl
def t_m15_17_120_9 : CertTree := (P 0x95898071a35c48473a393331)
theorem ct_m15_17_120_9 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 80 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_9 = true := by rfl
def t_m15_17_120_10 : CertTree := (P 0x5f5a574b4846423a373331)
theorem ct_m15_17_120_10 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 81 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_10 = true := by rfl
def t_m15_17_120_11 : CertTree := (P 0x4a413a3933312a)
theorem ct_m15_17_120_11 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 86 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_11 = true := by rfl
def t_m15_17_120_12 : CertTree := (B 0 54 (P 0x615f5540) (P 0x5d40))
theorem ct_m15_17_120_12 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 87 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_12 = true := by rfl
def t_m15_17_120_13 : CertTree := (P 0x53504f3a)
theorem ct_m15_17_120_13 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 92 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_13 = true := by rfl
def t_m15_17_120_14 : CertTree := (B 0x624d413833312e2a25 92 (P 0x48433a37) (B 0x5c53 59 (P 0x48433a343021) (B 0x30 54 (P 0x48403a2b) (B 0 81 (P 0x5f48372d) (B 0x482d 74 (P 0x4934) (B 0x34 50 (P 0x544540) (P 0x5d40)))))))
theorem ct_m15_17_120_14 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 95 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_14 = true := by rfl
def t_m15_17_120_15 : CertTree := (B 0x3933312d25 86 (P 0x695c594b4a28) (B 0x4b28 59 (P 0x6f6c5a4e43343021) (B 0x4330 80 (P 0x5c4c47462e1f) (B 0x2e 92 (P 0x58564c22) (B 0x51 44 (P 0x45423f3c) (B 0x3a 54 (P 0x402b) (B 0x48 50 (P 0x6461605a45) (B 0 87 (P 0x403c27) (P 0x5e4540)))))))))
theorem ct_m15_17_120_15 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 96 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_15 = true := by rfl
def t_m15_17_120_16 : CertTree := (B 0xb0a7484543423f31302e 96 (B 0x5a4637 59 (P 0x5c) (P 0x49)) (P 0x4b37))
theorem ct_m15_17_120_16 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 102 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_16 = true := by rfl
def t_m15_17_120_17 : CertTree := (B 0xb0484741403a39373531302e2b2a 54 (P 0x6649) (P 0x5849))
theorem ct_m15_17_120_17 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 107 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_17 = true := by rfl
def t_m15_17_120_18 : CertTree := (B 0x4d3e322a29251f1b16 72 (P 0x5730b8b5afa2816c6847) (B 0 92 (P 0x575344413a34302e2b22) (B 0 102 (P 0x413734302e2d2b18) (B 0 29 (B 0x44403f3a373433302712 66 (P 0x554b) (P 0x6255)) (B 0 54 (P 0x3db3b0a959534a443735) (B 0x53 74 (P 0x8c816c683430) (B 0x34 81 (P 0x656257444137332d1e) (B 0x2d 59 (P 0x614b44a6a2a0574e3a3021) (B 0x4e3a30 87 (P 0x8d6c57423f) (P 0x8c6c))))))))))
theorem ct_m15_17_120_18 : checkOneKTree (-15) (122) 17 120 0x100484190c305060844900124020000 0x1000000000000000000000000020000 0x30480190c325860a4c908964204820 110 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_17_120_18 = true := by rfl
def hp1Cert_m15_17_120 : List CertTree := [t_m15_17_120_0,t_m15_17_120_1,t_m15_17_120_2,t_m15_17_120_3,t_m15_17_120_4,t_m15_17_120_5,t_m15_17_120_6,t_m15_17_120_7,t_m15_17_120_8,t_m15_17_120_9,t_m15_17_120_10,t_m15_17_120_11,t_m15_17_120_12,t_m15_17_120_13,t_m15_17_120_14,t_m15_17_120_15,t_m15_17_120_16,t_m15_17_120_17,t_m15_17_120_18]

theorem checkHp1_m15_17_120 : checkKAll (-15) (122) 17 120 (Nat.land 0x100484190c305060844900124020000 (rangeMask 17 120)) (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_17_120 = true := by
  have hPc : (Nat.land 0x100484190c305060844900124020000 (rangeMask 17 120)) = 0x100484190c305060844900124020000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000000020000 := by rfl
  have hRem : (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 17) (Nat.shiftLeft 1 120)) (-15))))) = 0x30480190c325860a4c908964204820 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m15_17_120
  refine checkKAll_of_dirs (cs1 := [t_m15_17_120_8,t_m15_17_120_9,t_m15_17_120_10,t_m15_17_120_11,t_m15_17_120_12,t_m15_17_120_13,t_m15_17_120_14,t_m15_17_120_15,t_m15_17_120_16,t_m15_17_120_17,t_m15_17_120_18]) (aBits := [26,29,32,44,47,50,54,59,65,66]) (bBits := [72,74,80,81,86,87,92,95,96,102,107,110]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m15_17_120_0 ?_; refine checkKDirList_cons_tree ct_m15_17_120_1 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m15_17_120_2 ?_; refine checkKDirList_cons_tree ct_m15_17_120_3 ?_; refine checkKDirList_cons_tree ct_m15_17_120_4 ?_; refine checkKDirList_cons_tree ct_m15_17_120_5 ?_; refine checkKDirList_cons_tree ct_m15_17_120_6 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m15_17_120_7_k ?_; rfl
  · refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m15_17_120_8 ?_; refine checkKDirList_cons_tree ct_m15_17_120_9 ?_; refine checkKDirList_cons_tree ct_m15_17_120_10 ?_; refine checkKDirList_cons_tree ct_m15_17_120_11 ?_; refine checkKDirList_cons_tree ct_m15_17_120_12 ?_; refine checkKDirList_cons_tree ct_m15_17_120_13 ?_; refine checkKDirList_cons_tree ct_m15_17_120_14 ?_; refine checkKDirList_cons_tree ct_m15_17_120_15 ?_; refine checkKDirList_cons_tree ct_m15_17_120_16 ?_; refine checkKDirList_cons_tree ct_m15_17_120_17 ?_; refine checkKDirList_cons_tree ct_m15_17_120_18 ?_; rfl

def hp0Cert_m15_17 : List (List CertTree) := [hp1Cert_m15_17_102,hp1Cert_m15_17_107,hp1Cert_m15_17_110,hp1Cert_m15_17_120]

theorem checkHp0_m15_17 : checkHp0Cert (-15) 0x100484190c305060844900124020000 17 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) [26,29,32,44,47,50,54,59,65,66,72,74,80,81,86,87,92,95,96,102,107,110,120] hp0Cert_m15_17 = true := by
  unfold hp0Cert_m15_17
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_17_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_17_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_17_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_17_120 ?_
  rfl

def hp1Cert_m15_26_102 : List CertTree :=
[(B 0x3f37 47 (P 0x5a4c4b4946454342) (B 0 50 (P 0x52514e4b464542) (B 0 66 (P 0x5a499d9897696657) (B 0 95 (P 0xa9a19e9586625c53504d41) (B 0x3a 54 (P 0x6e66594e) (B 0 86 (P 0x7e6f5c594a4643) (B 0x46 32 (P 0x5755454342) (B 0x4342 96 (P 0x5a4c4b494845) (B 0x6055453c 72 (P 0x6c6b514e) (P 0x6751)))))))))),(P 0x69635d5a54514e4b484543423f3c373634333130),(B 0x4537 32 (P 0x5d5b54514b4943423d3c) (B 0x43 50 (P 0x403c) (B 0x554e3c 72 (P 0x5d54514642) (B 0x46 54 (P 0x7064625d5956) (B 0 74 (P 0x4f4b4440) (B 0x54 65 (P 0x4d4b49) (B 0 81 (B 0x6f4b 47 (P 0x5d5b4f3d) (P 0x5a3d39)) (P 0x6461605d4b)))))))),(P 0x5a514e4b4543423f),(B 0x665a5543a69d6e5c4e4b3f 66 (P 0x4c48) (B 0x4c 47 (P 0x51) (P 0x5b))),(P 0x706d6c6554534e46),(P 0x4c4b),(P 0x64605552514e4643),(B 0x6b55a69a5f504e463f3e 47 (P 0x5d5a514b) (P 0x5a)),(P 0x5a514e4b4543423f),(B 0x6f594a433f3837 54 (P 0x50) (B 0x6556 59 (P 0x836d6c5d554536) (B 0x5545 66 (P 0x48) (P 0x605d5c)))),(B 0x53443f3d333130 54 (P 0x5956504e4a) (B 0x6e5f50 66 (B 0x956b666556 32 D (P 0x48)) (P 0x6656))),(P 0x5d5c53504e4642413f3c),(P 0x695d5a54514e4b4845423f3c373634333130)]

theorem checkHp1_m15_26_102 : checkKAll (-15) (113) 26 102 (Nat.land 0x100484190c305060844900124020000 (rangeMask 26 102)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_26_102 = true := by rfl

def hp1Cert_m15_26_107 : List CertTree :=
[(B 0x44352319 102 (B 0x4e47413f373315 96 (P 0x4b4642) (B 0xa35d45423c 54 (P 0x504f4a) (P 0x846050))) D),(B 0x5d4e474442413f3d3c3735 54 (P 0x504a) (P 0x5f5250))]

theorem checkHp1_m15_26_107 : checkKAll (-15) (118) 26 107 (Nat.land 0x100484190c305060844900124020000 (rangeMask 26 107)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (peelOutside (118) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_26_107 = true := by rfl

def hp1Cert_m15_26_110 : List CertTree :=
[(B 0x32201c19 102 (P 0x4d46454442413f3e3c15) D),(B 0x4d43413e343332 102 (P 0x45443f3630) D),(P 0x4d464443),(B 0x32201c19 102 (P 0x4d46454442413f3e3c15) D)]

theorem checkHp1_m15_26_110 : checkKAll (-15) (121) 26 110 (Nat.land 0x100484190c305060844900124020000 (rangeMask 26 110)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 110)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_26_110 = true := by rfl

def t_m15_26_120_0 : CertTree := (B 0x3c36302d27252421 47 (P 0x4e4b4542403f3d1c) (B 0x2b 102 (B 0x69af575495605d4b4845423f3328 32 (P 0x1f) (P 0x1c)) (B 0x423f28 32 (B 0x43331f 65 (P 0x695754514b3431) (B 0 87 (P 0xaf9257544b4540) (B 0 54 (P 0x6e5351af35) (B 0 66 (P 0x6692846e575434) (B 0 110 (P 0x624644413e34) (B 0 107 (P 0x65a6504744414034) (B 0x40 96 (P 0xac926e57544b483d) (B 0x4b48 59 (P 0x716f57544e) (B 0x6651afac4e3a 74 (P 0x61) (P 0x5e)))))))))) (B 0x4b4034331c 107 (P 0x4e473d) (B 0x3d 110 (P 0x6246413e3a) (B 0xac3a 87 (P 0x4e45) (B 0x51 80 (B 0 66 (P 0x55) (P 0x63)) (P 0x58))))))))
theorem ct_m15_26_120_0 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 29 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_0 = true := by rfl
def t_m15_26_120_1 : CertTree := (B 0x51b0afa1a057483c3930 54 (P 0x91908d59) (B 0 72 (P 0x9168) (B 0 74 (P 0x8268) (B 0 95 (P 0x5e5c4d3d37) (B 0 107 (P 0x6550443a) (B 0 110 (P 0x5246413a32) (B 0x3d37 66 (P 0x523a) (B 0 80 (P 0x6d52a362) (B 0 86 (P 0x523a) (B 0 92 (P 0x493a) (B 0 59 (B 0x4b 87 (B 0 50 (P 0x46) (B 0 96 (P 0x4c) (P 0x40))) (P 0x49)) (B 0 87 (P 0x49) (B 0x9858 65 (P 0x6b64) (B 0 81 (P 0x4f) (B 0 44 (B 0 102 (B 0 50 (B 0 96 (P 0x5b4c) (P 0x4f40)) (P 0x5546)) (P 0x493a)) (B 0 102 (P 0x493a) (B 0 50 (P 0x5546) (B 0 96 (P 0x5b4c) (P 0x4f40)))))))))))))))))))
theorem ct_m15_26_120_1 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 32 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_1 = true := by rfl
def t_m15_26_120_2 : CertTree := (B 0x34332d25 47 (P 0x484645423d3c2b) (B 0x24 86 (P 0x4a4645423c383631) (B 0x43 87 (P 0xaca99a6f6c60574e48454230) (B 0x30 96 (P 0x756f60574e4b49483c39) (B 0x9560 50 (P 0x5754524b48403c372e27) (B 0x3c2e 95 (P 0x8f705d555349412f) (B 0x55 66 (P 0x9386846f5748) (B 0 80 (P 0x695e5d504c453e37) (B 0x5dbba998704c4537 54 (B 0x6359 92 (P 0x6d) (P 0x2b)) (P 0x8863))))))))))
theorem ct_m15_26_120_2 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 44 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_2 = true := by rfl
def t_m15_26_120_3 : CertTree := (B 0xa1a057483934332d25 50 D (B 0 96 (P 0x27) (B 0x3c2e 86 (P 0x31) (B 0 92 (P 0x40) (B 0 54 (P 0x322b) (B 0x9566512b 59 (P 0x767163605d523a) (B 0 72 (P 0x8b867168) (B 0 74 (P 0x523f) (P 0x8b836352)))))))))
theorem ct_m15_26_120_3 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 47 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_3 = true := by rfl
def t_m15_26_120_4 : CertTree := (P 0x574b4845423c343330)
theorem ct_m15_26_120_4 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 50 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_4 = true := by rfl
def t_m15_26_120_5 : CertTree := (B 0x6c5d4e49423a3433 72 (P 0x3f) (B 0x636154 50 (P 0x483d) (B 0x906f5548 54 (P 0x6d) (P 0x4c))))
theorem ct_m15_26_120_5 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 59 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_5 = true := by rfl
def t_m15_26_120_6 : CertTree := (P 0x4842)
theorem ct_m15_26_120_6 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 65 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_6 = true := by rfl
def t_m15_26_120_7 : CertTree := (P 0x6d69625f5a5048423e)
theorem ct_m15_26_120_7 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 66 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_7 = true := by rfl
def t_m15_26_120_8 : CertTree := (P 0x4842)
theorem ct_m15_26_120_8 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 72 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_26_120_8 = true := by rfl
def t_m15_26_120_9 : CertTree := (P 0x4842)
theorem ct_m15_26_120_9 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 74 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_9 = true := by rfl
def t_m15_26_120_10 : CertTree := (P 0x6d69625f5a5048423e)
theorem ct_m15_26_120_10 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 80 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_10 = true := by rfl
def t_m15_26_120_11 : CertTree := (P 0x4842)
theorem ct_m15_26_120_11 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 81 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_11 = true := by rfl
def t_m15_26_120_12 : CertTree := (B 0x6c5d4e49423a3433 54 (P 0x51) (P 0x51))
theorem ct_m15_26_120_12 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 87 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_12 = true := by rfl
def t_m15_26_120_13 : CertTree := (B 0xb5434134332f2d 50 (P 0x403c) (B 0x483c 86 (P 0x31) (B 0x987a6b5c 66 (P 0x45) (P 0x6d6255535037))))
theorem ct_m15_26_120_13 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 95 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_13 = true := by rfl
def t_m15_26_120_14 : CertTree := (P 0x574b4845423c343330)
theorem ct_m15_26_120_14 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 96 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_14 = true := by rfl
def t_m15_26_120_15 : CertTree := (B 0x342d25 47 (P 0x484645423d3c2b) (B 0x24 86 (P 0x4a4645423c38363331) (B 0xa143 59 (P 0x656057544e4b4948453c363330) (B 0 96 (P 0xa38e866f60574e4b49483c3933) (B 0x9560 50 (P 0x5754524b48403c37332e27) (B 0x3c2e 95 (P 0x8f705d555349412f) (B 0x55 54 (P 0xb091706f5d593a28) (B 0 66 (P 0x857f6f6d5748) (B 0 80 (P 0x8869625d504c453e37) (P 0x5d48b0a99891704c4537))))))))))
theorem ct_m15_26_120_15 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 102 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_15 = true := by rfl
def t_m15_26_120_16 : CertTree := (P 0x4b47444341403d3c)
theorem ct_m15_26_120_16 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 107 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_16 = true := by rfl
def t_m15_26_120_17 : CertTree := (B 0x4d3e34322d281f1e 107 (P 0x624b46444341403d3c3130) (B 0x44 72 (P 0x5742b0a9a6a295816c685c47) (B 0x5c 54 (P 0x62534a3d3a3735) (B 0 74 (P 0x524241b0aca6a46c5d3a) (B 0 87 (B 0x6c5d4e4233 66 (P 0x62575641) (P 0x5792695641)) (P 0x625753b3b0aca9a6a26c))))))
theorem ct_m15_26_120_17 : checkOneKTree (-15) (131) 26 120 0x100484190c305060844900124000000 0x1000000000000000000000004000000 0x30480190c325860a4c908960224000 110 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_26_120_17 = true := by rfl
def hp1Cert_m15_26_120 : List CertTree := [t_m15_26_120_0,t_m15_26_120_1,t_m15_26_120_2,t_m15_26_120_3,t_m15_26_120_4,t_m15_26_120_5,t_m15_26_120_6,t_m15_26_120_7,t_m15_26_120_8,t_m15_26_120_9,t_m15_26_120_10,t_m15_26_120_11,t_m15_26_120_12,t_m15_26_120_13,t_m15_26_120_14,t_m15_26_120_15,t_m15_26_120_16,t_m15_26_120_17]

theorem checkHp1_m15_26_120 : checkKAll (-15) (131) 26 120 (Nat.land 0x100484190c305060844900124020000 (rangeMask 26 120)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 120)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 120)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_26_120 = true := by
  have hPc : (Nat.land 0x100484190c305060844900124020000 (rangeMask 26 120)) = 0x100484190c305060844900124000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000004000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 120)) (-15))))) = 0x30480190c325860a4c908960224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m15_26_120
  refine checkKAll_of_dirs (cs1 := [t_m15_26_120_9,t_m15_26_120_10,t_m15_26_120_11,t_m15_26_120_12,t_m15_26_120_13,t_m15_26_120_14,t_m15_26_120_15,t_m15_26_120_16,t_m15_26_120_17]) (aBits := [29,32,44,47,50,54,59,65,66,72]) (bBits := [74,80,81,86,87,92,95,96,102,107,110]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m15_26_120_0 ?_; refine checkKDirList_cons_tree ct_m15_26_120_1 ?_; refine checkKDirList_cons_tree ct_m15_26_120_2 ?_; refine checkKDirList_cons_tree ct_m15_26_120_3 ?_; refine checkKDirList_cons_tree ct_m15_26_120_4 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m15_26_120_5 ?_; refine checkKDirList_cons_tree ct_m15_26_120_6 ?_; refine checkKDirList_cons_tree ct_m15_26_120_7 ?_; refine checkKDirList_cons_tree ct_m15_26_120_8 ?_; rfl
  · refine checkKDirList_cons_tree ct_m15_26_120_9 ?_; refine checkKDirList_cons_tree ct_m15_26_120_10 ?_; refine checkKDirList_cons_tree ct_m15_26_120_11 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m15_26_120_12 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m15_26_120_13 ?_; refine checkKDirList_cons_tree ct_m15_26_120_14 ?_; refine checkKDirList_cons_tree ct_m15_26_120_15 ?_; refine checkKDirList_cons_tree ct_m15_26_120_16 ?_; refine checkKDirList_cons_tree ct_m15_26_120_17 ?_; rfl

def hp0Cert_m15_26 : List (List CertTree) := [hp1Cert_m15_26_102,hp1Cert_m15_26_107,hp1Cert_m15_26_110,hp1Cert_m15_26_120]

theorem checkHp0_m15_26 : checkHp0Cert (-15) 0x100484190c305060844900124020000 26 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) [29,32,44,47,50,54,59,65,66,72,74,80,81,86,87,92,95,96,102,107,110,120] hp0Cert_m15_26 = true := by
  unfold hp0Cert_m15_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_26_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_26_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_26_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_26_120 ?_
  rfl

def hp1Cert_m15_29_102 : List CertTree :=
[(B 0x514e43423f3a39373634312d 54 (P 0x6f6e41) (B 0 59 (P 0x5b5754494845) (B 0x6f 72 (P 0x5849484645) (B 0x5d 95 (P 0x625c58504d) (B 0x46 92 (P 0x655f5350) (B 0x49 96 (P 0x614c4b48) (B 0x4845 80 (P 0x55) (P 0x8c58)))))))),(B 0x665d5754514e49484543403f 54 (P 0x41) (B 0 59 (P 0x60) (B 0 72 (P 0x46) (B 0 74 (P 0x44) (B 0 80 (P 0x3e) (B 0 50 (B 0 66 (P 0x3d) (P 0x5f5e4c)) (B 0 81 (P 0x3d) (B 0 65 (B 0 66 (P 0x715e4c) (P 0x4d4c)) (B 0 66 (P 0x4d4c) (P 0x5f5e4c)))))))))),(B 0x8f6e695245403f3d36 54 (P 0x4a4137) (B 0x614e37 66 (P 0x56494342) (P 0x877e666042))),(P 0x504a4541403f),(P 0x534e49),(P 0x4d43),(P 0x4d43),(P 0x534e49),(P 0x605856514d4c4544403f),(P 0x4e),(B 0x8f6e69574e494845403f3d36 65 (P 0x554c) (B 0x6563 80 (P 0x3e) (P 0x5c))),(B 0x655c564e4a49 54 (P 0x5f4f) (P 0x6f4f)),(B 0x4544403f3b3632312d 54 (P 0x5956504f4e49424137) (B 0x56504e37 72 (P 0x6e68605d53) (B 0x8f867e6e5f53 81 (P 0x5c48) (P 0x71)))),(B 0x5c53504e4d4542413f 92 (P 0x5d4940) (B 0x40 66 (B 0x62 65 (P 0x64) (P 0x5a)) (P 0x6b62))),(B 0x9e4e4b42403f3d3a2a 47 (P 0x8f5a5752514c43) (B 0x605251 54 (P 0x584c4a) (P 0x6361)))]

theorem checkHp1_m15_29_102 : checkKAll (-15) (116) 29 102 (Nat.land 0x100484190c305060844900124020000 (rangeMask 29 102)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 102)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 102)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_29_102 = true := by rfl

def hp1Cert_m15_29_107 : List CertTree :=
[(B 0x47302c23211916 102 (P 0x56504e444342413f15) D),(B 0x4741403f3635312d2c2827231f 54 (P 0x53504a49423a3732) (B 0x4e 66 (B 0xac5f5644423e 72 D (P 0x8365)) (P 0x5faca9a19e93926c5d56)))]

theorem checkHp1_m15_29_107 : checkKAll (-15) (121) 29 107 (Nat.land 0x100484190c305060844900124020000 (rangeMask 29 107)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 107)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_29_107 = true := by rfl

def hp1Cert_m15_29_110 : List CertTree :=
[(B 0x3932302b2a21201c16 102 (P 0x534e4d4644434241403f3e18) D),(B 0x4e4d464441 54 (P 0x50) (P 0x53)),(B 0x322b201c16 102 (B 0xa64e4d46444241403f3e18 54 (P 0x5650) (P 0x5853)) D)]

theorem checkHp1_m15_29_110 : checkKAll (-15) (124) 29 110 (Nat.land 0x100484190c305060844900124020000 (rangeMask 29 110)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (peelOutside (124) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 110)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_29_110 = true := by rfl

def t_m15_29_120_0 : CertTree := (B 0x46433f3c3736342e2d 87 (P 0x4e45403d) (B 0x51 65 (P 0x45403d) (B 0x54 96 (P 0x48) (B 0x4b 107 (P 0x5040) (B 0x40 110 (P 0x623a) (B 0x3a 50 D (B 0 54 (P 0x6e) (B 0 59 (P 0x4e) (B 0 66 (P 0x66) (B 0 86 (P 0x52) (P 0x55)))))))))))
theorem ct_m15_29_120_0 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 32 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_0 = true := by rfl
def t_m15_29_120_1 : CertTree := (B 0x43312d28 50 (P 0x4b48423f3d3c) (B 0x27 96 (P 0x4842403f3d3c2a) (B 0x603c 74 (P 0x6c5d4e3f30) (B 0x5d523f 92 (P 0x2e) (B 0x5140 87 (P 0x67584e4233) (B 0x33 80 (P 0x4c4b45) (B 0x633a 86 (B 0x584a34 54 (P 0x6d5f56) (P 0x56)) (P 0x956d34))))))))
theorem ct_m15_29_120_1 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 47 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_1 = true := by rfl
def t_m15_29_120_2 : CertTree := (B 0x433c36312d28 74 D (B 0x3f 59 (P 0x4b484645) (B 0x30 54 (P 0xa35944) (B 0 96 (P 0x48464540) (B 0x40 80 (P 0x6e635a54452b) (B 0x45 66 (P 0x71625ca95f4d4846) (B 0x4837 72 (P 0x6865625242) (B 0xa99452423d 86 (P 0x4b34) (B 0x34 92 (P 0x2e) (P 0x8b66))))))))))
theorem ct_m15_29_120_2 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 50 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_2 = true := by rfl
def t_m15_29_120_3 : CertTree := (P 0x44433c312d)
theorem ct_m15_29_120_3 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 54 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_3 = true := by rfl
def t_m15_29_120_4 : CertTree := (B 0x43403f31 72 (P 0x6865514e3d33) (B 0x956c653d 54 (P 0x6b5f4f4d3a) (P 0x4f)))
theorem ct_m15_29_120_4 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 59 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_4 = true := by rfl
def t_m15_29_120_5 : CertTree := (B 0x4e4b433c 47 (P 0x9a927571524c) (P 0x52514c))
theorem ct_m15_29_120_5 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 65 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_5 = true := by rfl
def t_m15_29_120_6 : CertTree := (P 0x92645c554e4d4b48463c)
theorem ct_m15_29_120_6 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 66 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_6 = true := by rfl
def t_m15_29_120_7 : CertTree := (P 0x4b484643)
theorem ct_m15_29_120_7 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 72 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_7 = true := by rfl
def t_m15_29_120_8 : CertTree := (P 0x48464340)
theorem ct_m15_29_120_8 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 74 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) false t_m15_29_120_8 = true := by rfl
def t_m15_29_120_9 : CertTree := (P 0x45433c)
theorem ct_m15_29_120_9 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 80 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_9 = true := by rfl
def t_m15_29_120_10 : CertTree := (B 0x6f59524e4b4a433c 54 (P 0x4d) (P 0x56))
theorem ct_m15_29_120_10 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 86 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_10 = true := by rfl
def t_m15_29_120_11 : CertTree := (B 0x5852514e43423d3c 74 (P 0x3f) (B 0x816f40 54 (P 0x544d) (P 0x4c)))
theorem ct_m15_29_120_11 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 87 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_11 = true := by rfl
def t_m15_29_120_12 : CertTree := (B 0x4d433c3a312d 74 (P 0x625d403f30) (B 0x403f 47 (P 0x6f635d545233) (P 0x5d)))
theorem ct_m15_29_120_12 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 95 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_12 = true := by rfl
def t_m15_29_120_13 : CertTree := (B 0x4f4843 66 (P 0x4d) (B 0x66 72 (P 0x53) (P 0x60)))
theorem ct_m15_29_120_13 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 96 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_13 = true := by rfl
def t_m15_29_120_14 : CertTree := (B 0x4333312d28 74 (P 0x6c685d4e3f30) (B 0x5d3f 50 (P 0x3d3c) (B 0x27 96 (P 0x4842403c2a) (B 0x634e3c 92 (P 0x2e) (B 0x5140 80 (P 0x453a36) (B 0x6f91584c3a 65 (P 0x49) (P 0x36)))))))
theorem ct_m15_29_120_14 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 102 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_14 = true := by rfl
def t_m15_29_120_15 : CertTree := (P 0x4b47464443403f2c2821)
theorem ct_m15_29_120_15 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 107 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_15 = true := by rfl
def t_m15_29_120_16 : CertTree := (B 0x4d3e2d292821 54 (P 0x494644403f3c352b) (B 0x2b 81 (P 0x5755535048444137) (B 0x57 50 (P 0x454441403f3c3127) (B 0x27 96 (P 0x48464441403f3c2a) (B 0x3c 86 (P 0x524b4644413f34) (B 0x4b46 66 (B 0x48ac665c41 92 (B 0x62555344 65 (P 0x6e64) (B 0x64 47 (P 0x51) (P 0x2e))) (P 0x9253)) (P 0x6c625c53444137)))))))
theorem ct_m15_29_120_16 : checkOneKTree (-15) (134) 29 120 0x100484190c305060844900120000000 0x1000000000000000000000020000000 0x30480190c325860a4c908944220000 110 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) true t_m15_29_120_16 = true := by rfl
def hp1Cert_m15_29_120 : List CertTree := [t_m15_29_120_0,t_m15_29_120_1,t_m15_29_120_2,t_m15_29_120_3,t_m15_29_120_4,t_m15_29_120_5,t_m15_29_120_6,t_m15_29_120_7,t_m15_29_120_8,t_m15_29_120_9,t_m15_29_120_10,t_m15_29_120_11,t_m15_29_120_12,t_m15_29_120_13,t_m15_29_120_14,t_m15_29_120_15,t_m15_29_120_16]

theorem checkHp1_m15_29_120 : checkKAll (-15) (134) 29 120 (Nat.land 0x100484190c305060844900124020000 (rangeMask 29 120)) (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (-15))))) (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) hp1Cert_m15_29_120 = true := by
  have hPc : (Nat.land 0x100484190c305060844900124020000 (rangeMask 29 120)) = 0x100484190c305060844900120000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) = 0x1000000000000000000000020000000 := by rfl
  have hRem : (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 29) (Nat.shiftLeft 1 120)) (-15))))) = 0x30480190c325860a4c908944220000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m15_29_120
  refine checkKAll_of_dirs (cs1 := [t_m15_29_120_9,t_m15_29_120_10,t_m15_29_120_11,t_m15_29_120_12,t_m15_29_120_13,t_m15_29_120_14,t_m15_29_120_15,t_m15_29_120_16]) (aBits := [32,44,47,50,54,59,65,66,72,74]) (bBits := [80,81,86,87,92,95,96,102,107,110]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m15_29_120_0 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m15_29_120_1 ?_; refine checkKDirList_cons_tree ct_m15_29_120_2 ?_; refine checkKDirList_cons_tree ct_m15_29_120_3 ?_; refine checkKDirList_cons_tree ct_m15_29_120_4 ?_; refine checkKDirList_cons_tree ct_m15_29_120_5 ?_; refine checkKDirList_cons_tree ct_m15_29_120_6 ?_; refine checkKDirList_cons_tree ct_m15_29_120_7 ?_; refine checkKDirList_cons_tree ct_m15_29_120_8 ?_; rfl
  · refine checkKDirList_cons_tree ct_m15_29_120_9 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m15_29_120_10 ?_; refine checkKDirList_cons_tree ct_m15_29_120_11 ?_; refine checkKDirList_cons_skip_dom rfl rfl ?_; refine checkKDirList_cons_tree ct_m15_29_120_12 ?_; refine checkKDirList_cons_tree ct_m15_29_120_13 ?_; refine checkKDirList_cons_tree ct_m15_29_120_14 ?_; refine checkKDirList_cons_tree ct_m15_29_120_15 ?_; refine checkKDirList_cons_tree ct_m15_29_120_16 ?_; rfl

def hp0Cert_m15_29 : List (List CertTree) := [hp1Cert_m15_29_102,hp1Cert_m15_29_107,hp1Cert_m15_29_110,hp1Cert_m15_29_120]

theorem checkHp0_m15_29 : checkHp0Cert (-15) 0x100484190c305060844900124020000 29 (inExtraK0 (-15)) (inExtra (-15)) (inLoss (-15)) [32,44,47,50,54,59,65,66,72,74,80,81,86,87,92,95,96,102,107,110,120] hp0Cert_m15_29 = true := by
  unfold hp0Cert_m15_29
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_29_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_29_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_29_110 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m15_29_120 ?_
  rfl

end Gk04
