import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets

namespace Gk04
open CertTree

def hp1Cert_m25_51_60 : List CertTree :=
[(P 0x6957555251),(P 0x696664615d5b5a58575552)]

theorem checkHp1_m25_51_60 : checkKAll (-25) (86) 51 60 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 60)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (peelOutside (86) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 60)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_60 = true := by rfl

def hp1Cert_m25_51_72 : List CertTree :=
[(B 0x4946433d37 57 (P 0x97858275726a6966635d58554c39) (B 0x8576736a69615b8a846c675e574c 60 (P 0x4842) D)),(B 0x635d4e8e5e5754514c494643 60 (P 0x8764615b4f) D),(P 0x6967666463615a58525148464543423f3d)]

theorem checkHp1_m25_51_72 : checkKAll (-25) (98) 51 72 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 72)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 72)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 72)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_72 = true := by rfl

def hp1Cert_m25_51_84 : List CertTree :=
[(B 0x46433d3a37 57 (P 0x615e575452514b494839) (B 0x49 60 (P 0x6a66645d57948e695a5554524e3c) (P 0x82736a67614f8d6c69645a524b453c))),(B 0x4946433d3a393734 60 (P 0x6c6a6964615a55544b484533) (P 0x736c6a69645b52514c4b4533)),(P 0x67548e8d7f7c6c696463615e5b5552494645433d3c3a3734),(P 0x5452514f4e4c49484645433f3d3c3a37)]

theorem checkHp1_m25_51_84 : checkKAll (-25) (110) 51 84 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 84)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (peelOutside (110) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 84)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_84 = true := by rfl

def hp1Cert_m25_51_96 : List CertTree :=
[(B 0x493d37342e2825 60 (B 0x464027 72 (P 0x8b665a876c696154514f48453c) (B 0x695d524e453c 84 (P 0x544f4b4842302a) (P 0x57544342302a))) (B 0x615a46454027 72 (P 0x665854514f4c4233) (B 0x6a67857e75694f3c 84 (P 0x58423f3630) D))),(B 0x61978b85817e75695d5a525149484645403d3c3937342e28 84 (P 0x4b2a) (B 0x2a 72 D (K 0))),(P 0x82766c6a6964615e5d5b524948464543403d3c3937342e)]

theorem checkHp1_m25_51_96 : checkKAll (-25) (122) 51 96 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 96)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 96)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_96 = true := by rfl

def hp1Cert_m25_51_99 : List CertTree :=
[(B 0x4e45423c39 60 (P 0x916a615d5a54514b40) (B 0x5a4640 72 (P 0x5d5b5754514f48) (B 0x7566615b524f 57 (P 0x5e3d) (P 0x3a)))),(B 0x433d3a 54 (B 0x55544e494845 60 (P 0x615a46) (P 0x63574b)) (B 0x4c93645e5249 60 (P 0x55544b) (B 0x69584b3c 72 (P 0x5d) (P 0x61)))),(B 0 54 (P 0x4e494840) (B 0x694b4645 72 (P 0x575552514f4948) (B 0x7f666152514f48 84 (X 0x544c4342 LeafCert.inExtraK0) (K 0x645b4c4342)))),(P 0x58574e4c49),(B 0x6c5143 54 (P 0x575554524c484645) (P 0x635b5a55544c4b4645)),(B 0x45423c39 60 (B 0x694640 84 (P 0x5554) (P 0x918e7c646154)) (P 0x64615a4b4640))]

theorem checkHp1_m25_51_99 : checkKAll (-25) (125) 51 99 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 99)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_99 = true := by rfl

def hp1Cert_m25_51_102 : List CertTree :=
[(B 0x6764615b5855524f4c49433d3a3734312d2b2825 72 (P 0x857673706a57) (B 0x66a357 84 (P 0x30) (P 0x513f3c33))),(B 0x49433d3a3734312e2a2825 60 (B 0x6939 54 (P 0x8b6a64615b5855524c) (P 0x27)) (P 0x5748a08a846964615a524b)),(B 0x3c33 57 (B 0x695d5a423f 54 (P 0x815b514e4b45403734) (P 0x646355514e4b45403734)) (B 0x694b 54 (B 0x5b4e403f3734 72 (P 0x42) (P 0x5a58574f4846)) (B 0x5a554e423f3734 84 (B 0x6a6361908d8764433a 72 (P 0x48) (X 0 LeafCert.inExtraK0)) (P 0x6c665d5b544c4945433a)))),(B 0x613d3a3734 54 (P 0x9d978869645d554e4c43403f) (P 0x665e5d585755524e4c46453f3c36)),(B 0x3a373431 54 (P 0x8d645e4f4e45423f3c) (B 0x3f 57 (P 0x916490695b5a554f4b45434036) (P 0x615497908d876c69645b5a554b454336))),(B 0x49433d3a3734312e2a2825 54 (P 0x2d) (B 0x6a696764615b5855524f4c39 84 (P 0xa35d30) (P 0x4b3630))),(B 0x676664615b5855524f4c49433d3a3734312b2825 72 (B 0x76706a 57 (P 0x3c) (P 0x5451)) (B 0 84 (B 0x423ca0543f 57 (P 0x575130) (P 0x51)) (P 0x706a543f)))]

theorem checkHp1_m25_51_102 : checkKAll (-25) (128) 51 102 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 102)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_102 = true := by rfl

def t_m25_51_105_0 : CertTree := (B 0x302825 60 (B 0x64554c493d3a3734ab4631 96 (B 0x6158524e2a 57 (B 0 99 (P 0x48) (P 0x42)) (P 0x6a)) (B 0x9d695b5a 99 (B 0x8e5845 57 (P 0x4e39) (P 0x24)) (P 0x4e27))) (B 0 96 (B 0xa266615a5197948e857c694e403f3c332a 99 (P 0x52) (P 0x7b6334)) (B 0x695a4b403c 99 (B 0x644e453f363427 57 (P 0x6755524c462b) (P 0x5554514f42372e)) (B 0x453734 57 (B 0x554e423f362e24 72 (P 0x52514f3d) (P 0x6461524f4c3d)) (P 0x826a66646155524f4e4c463a2e2b)))))
theorem ct_m25_51_105_0 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_51_105_0 = true := by rfl
def t_m25_51_105_1 : CertTree := (B 0x484643 54 (P 0x615e58524e4c49) (B 0x815e4c49 60 (P 0x615a5554) (B 0 96 (P 0x45) (B 0x524b 72 (P 0x6661) (P 0x6361)))))
theorem ct_m25_51_105_1 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_51_105_1 = true := by rfl
def t_m25_51_105_2 : CertTree := (B 0x3c3330 54 (P 0x4e4c31) (B 0x9c978e5445403f37 57 (B 0x816a5a34 72 (P 0x49) (P 0x615d524f)) (P 0x635d5a5852514c4934)))
theorem ct_m25_51_105_2 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_51_105_2 = true := by rfl
def t_m25_51_105_3 : CertTree := (B 0x3734 54 (P 0x615e5436) (P 0x7c615e3f3a))
theorem ct_m25_51_105_3 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_51_105_3 = true := by rfl
def t_m25_51_105_4 : CertTree := (B 0x3734 60 (P 0x52) (B 0x93615e5b4b3c 57 (P 0x6c6766635d39) (P 0x696764635752483d)))
theorem ct_m25_51_105_4 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_51_105_4 = true := by rfl
def t_m25_51_105_5 : CertTree := (B 0x3c3330 54 (P 0x4e31) (B 0x61a2978e5d5445403f 57 (P 0x645a3d34) (P 0x635a5251493d34)))
theorem ct_m25_51_105_5 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_51_105_5 = true := by rfl
def t_m25_51_105_6 : CertTree := (B 0 54 (B 0x97554f4e49483f 72 (P 0x585752) (P 0x676657)) (B 0x9749483f 84 (B 0x6c635e 72 (P 0x5d575146) (P 0x665b585752)) (B 0x635e 72 (B 0 60 (P 0x5d5752514c4b46) (B 0x675d584c4b46 96 D (X 0 LeafCert.inExtraK0))) (P 0x6188675857524c))))
theorem ct_m25_51_105_6 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_51_105_6 = true := by rfl
def t_m25_51_105_7 : CertTree := (B 0x302d2825 96 (B 0x4e3f3c332a 60 (B 0x64615855524c4946a2694031 57 (B 0 99 (P 0x42) (P 0x45)) (P 0x6a)) (B 0x5a525194857c6964614b40373431 57 D (P 0x2e))) (B 0x37 60 (B 0x4031 57 (P 0x826c6964615b5855524c49463d3c39342e) (B 0 99 (P 0x918e6a696664615b5855524c49463d342b) (P 0x5251978e695a58554e4c453f3c343324))) (B 0x644b3c3431 99 (B 0x8d87847b695a4f4e453f363327 57 (P 0x42) (P 0x48)) (B 0x45 57 (P 0x615b55524e4c49463d3a392b) (B 0x8769554e3f363324 84 (B 0x5d5b5a5754 72 (P 0x3d3a) (K 0x3a)) (P 0x615a49938d5b))))))
theorem ct_m25_51_105_7 : checkOneKTree (-25) (131) 51 105 0x249001001001248000000000000 0x200000000000008000000000000 0x30480190c225860a44908960224000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_51_105_7 = true := by rfl
def hp1Cert_m25_51_105 : List CertTree := [t_m25_51_105_0,t_m25_51_105_1,t_m25_51_105_2,t_m25_51_105_3,t_m25_51_105_4,t_m25_51_105_5,t_m25_51_105_6,t_m25_51_105_7]

theorem checkHp1_m25_51_105 : checkKAll (-25) (131) 51 105 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 105)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_105 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 105)) = 0x249001001001248000000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) = 0x200000000000008000000000000 := by rfl
  have hRem : (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 105)) (-25))))) = 0x30480190c225860a44908960224000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_51_105
  refine checkKAll_of_dirs (cs1 := [t_m25_51_105_4,t_m25_51_105_5,t_m25_51_105_6,t_m25_51_105_7]) (aBits := [54,57,60,72]) (bBits := [84,96,99,102]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_51_105_0 ?_; refine checkKDirList_cons_tree ct_m25_51_105_1 ?_; refine checkKDirList_cons_tree ct_m25_51_105_2 ?_; refine checkKDirList_cons_tree ct_m25_51_105_3 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_51_105_4 ?_; refine checkKDirList_cons_tree ct_m25_51_105_5 ?_; refine checkKDirList_cons_tree ct_m25_51_105_6 ?_; refine checkKDirList_cons_tree ct_m25_51_105_7 ?_; rfl

def hp1Cert_m25_51_117 : List CertTree :=
[(B 0x494643403d 102 (P 0x615b55524f4e4c) (B 0x8e644e 57 (P 0x51) (P 0x4c))),(B 0x433d 102 (P 0x69644e4642) (B 0x61554e4c42 99 (P 0x6c6358574f) (P 0x6c634f45))),(P 0x524f4b46),(P 0x55524c4b494643),(B 0x4946 99 (P 0x5d58524c45) (P 0x695d5a8e5845))]

theorem checkHp1_m25_51_117 : checkKAll (-25) (143) 51 117 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 117)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (peelOutside (143) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_117 = true := by rfl

def hp1Cert_m25_51_120 : List CertTree :=
[(B 0x4e4b48 57 (P 0x51) (P 0x49)),(B 0x2a25 54 (B 0x483c3933302d 60 (B 0x908d4f46432b28 102 (P 0x634e) (P 0x524e)) (B 0x9745 102 (P 0x544f4e31) (B 0x54 84 (B 0x644643 72 (P 0x4b493a) (B 0 96 (P 0x4e4b) (P 0x5752))) (P 0xae908e6c4e4643)))) (B 0x3d37b12e2b 60 (B 0x8e4f4c454340 105 D (P 0x51)) (B 0 102 (B 0x49965530 96 (B 0x694f 105 (P 0x5e58524b3c2d) (B 0x615a4b3c2d 72 D (P 0x51))) (P 0x695a544f4e4836)) (B 0x30 96 (P 0x756961544f4e4836) (B 0x904f 84 (P 0x635b4e4b48423f) (B 0 105 (B 0x9d694b46432d 72 (B 0x61528d815b 99 (K 0) (P 0x33)) (P 0x6661545251)) (P 0x8176695e4b463c2d))))))),(B 0x33302d2a 54 (P 0x3f3d2b) (B 0 105 (B 0x4c494643403d2e 96 D (P 0x695b5a4b)) (B 0x4642 102 (B 0x4e453a31 96 (P 0x6961555451) (B 0x5a555237 84 (P 0x8582645b4940) (B 0x544b494340 72 (P 0x51) (B 0 99 (P 0x5d48) (P 0x5848))))) (P 0x6c615d55524e49453a31)))),(B 0x826148433c3734 54 (P 0x52514b4642) (P 0x81676652514e463d3a)),(P 0x4b),(B 0x694b423c 54 D (P 0x5d5a5554463a)),(B 0x48433c3734 54 (P 0x6c5857514f4e4642) (P 0x6c8e825d52514e463d3a)),(B 0x433c3731 54 (P 0x5a57544e4b484542) (B 0x3a 96 (P 0x4b4036) (B 0x8769645a554b 84 (P 0x48453f) (P 0x484542)))),(B 0x46432e 54 (P 0x524c49) (B 0 96 (P 0x4f403c36) (B 0 102 (B 0x69645b3a3730 99 (P 0x91876c5a584f4b45) (B 0x45 72 D (B 0x67615a524e4833 84 (X 0 LeafCert.inExtraK0) (P 0x49)))) (B 0x66619d97918e8b85695a3a30 84 (P 0x49) (P 0x5d49))))),(B 0x4e4b48 57 (P 0x49) (P 0x51))]

theorem checkHp1_m25_51_120 : checkKAll (-25) (146) 51 120 (Nat.land 0x1200249001001001248048040000000 (rangeMask 51 120)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 120)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_51_120 = true := by rfl

def hp0Cert_m25_51 : List (List CertTree) := [hp1Cert_m25_51_60,hp1Cert_m25_51_72,hp1Cert_m25_51_84,hp1Cert_m25_51_96,hp1Cert_m25_51_99,hp1Cert_m25_51_102,hp1Cert_m25_51_105,hp1Cert_m25_51_117,hp1Cert_m25_51_120]

theorem checkHp0_m25_51 : checkHp0Cert (-25) 0x1200249001001001248048040000000 51 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [54,57,60,72,84,96,99,102,105,117,120] hp0Cert_m25_51 = true := by
  unfold hp0Cert_m25_51
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_51_120 ?_
  rfl

def hp1Cert_m25_54_60 : List CertTree :=
[]

theorem checkHp1_m25_54_60 : checkKAll (-25) (89) 54 60 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 60)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 60)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 60)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_60 = true := by rfl

def hp1Cert_m25_54_72 : List CertTree :=
[(B 0x615e7f766c6a67665d585451494846 60 (P 0x4f4c) D),(P 0x8e7c76696764615e58575554514f4c4948464542403f)]

theorem checkHp1_m25_54_72 : checkKAll (-25) (101) 54 72 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 72)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 72)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 72)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_72 = true := by rfl

def hp1Cert_m25_54_84 : List CertTree :=
[(B 0x575451 60 (P 0x5b5a55) (P 0x645852)),(B 0x695a55544f4e4943 72 (X 0x574b (LeafCert.neitherK0 [(80,[(-52,1),(-51,-1),(-45,-1),(-40,-2),(-33,1),(-28,1),(-27,1)]),(74,[(-52,-4),(-40,5),(-33,1),(-28,-4),(-22,3),(-15,-1)]),(57,[(-52,-2),(-40,3),(-28,-2),(-22,1)]),(39,[(-52,1),(-40,-2),(-33,1),(-28,1)]),(32,[(-52,-1),(-40,2),(-33,-2)]),(21,[(-45,-1)]),(44,[(-33,1)]),(26,[(-40,-1)])])) (X 0x945e5d5752514b46 (LeafCert.neither [21] [(39,[(-45,1)])] [39] [[(21,1),(26,-1),(32,-1),(39,2),(50,1),(57,-1),(74,1),(80,1),(86,-1),(87,-1),(92,1)]] 0 1 [(-45,1)]))),(K 0x64635e5d575554514f4b4948)]

theorem checkHp1_m25_54_84 : checkKAll (-25) (113) 54 84 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 84)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (peelOutside (113) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 84)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_84 = true := by rfl

def hp1Cert_m25_54_96 : List CertTree :=
[(B 0x4e48453f3c 84 (P 0x5a5755545143) (B 0x55544643 60 (P 0x8a69665e5a524b40) D)),(B 0x5a55544e4b4948 72 (B 0x5d 84 (P 0x64635251) (P 0x64635e57)) (P 0x76706a5d52)),(P 0x635d5554514e)]

theorem checkHp1_m25_54_96 : checkKAll (-25) (125) 54 96 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 96)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 96)) (peelOutside (125) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 96)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_96 = true := by rfl

def hp1Cert_m25_54_99 : List CertTree :=
[(B 0x6a6766645e5b5a58554f4c4946403d3a3937342e2d2b28 60 (P 0x4b484527) (P 0x4b484227)),(B 0x554e4946403d3a3734312d2b28 72 (P 0x5b575451) (B 0x643c 57 (P 0x2a) (P 0x5d5754514842))),(P 0x66575487766c6461514f484645423f),(B 0x5e4f4e3a373634 57 (B 0x94918e695a5554424039 72 (P 0x46) (P 0x573d)) (B 0x6c6a5d55424039 72 (P 0x514948463d) (X 0x4846 (LeafCert.inExtraNotLoss 0 1 [(-52,1),(-48,-5),(-33,2),(-22,-4)])))),(P 0x887c6a6967645b58554f4e4c494642403d3a393736342e2d2b2a28)]

theorem checkHp1_m25_54_99 : checkKAll (-25) (128) 54 99 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 99)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_99 = true := by rfl

def hp1Cert_m25_54_102 : List CertTree :=
[(B 0x39302d2b28 96 (B 0x4e48423f37362a 60 (P 0x6a5e58554c4946452e) (P 0x67665e5a55524f45434031)) (B 0x37 60 (P 0x645e9493908d87845b5a4e4842403f3127) (P 0x8b6f6c67665e5b58554f4c494645403d3a312e))),(B 0x845b4e403c3a37 57 (P 0x48464342) (B 0x544f42 72 (B 0x52 84 (P 0x5e5d5857514b3f) (P 0x5d938d695e58514b)) (B 0x52 84 (X 0x8d6a645e5857514b LeafCert.inExtraK0) (P 0x6a6964635d574c4b3f)))),(B 0x37 57 (P 0x423d) (B 0x9a665e5854514f4e4836 60 (P 0x9976756a8e5d575239) (K 0x936a645d574c4b4540))),(B 0x37 57 (P 0x5d5855514f4e46433d) (B 0x665e5854514f4e484236 60 (P 0x6a69638e5d57523f39) (K 0x9f94766a645d574c4b40))),(B 0x4ba0615b554e46403c3a37 57 (P 0x484342) (B 0x4542 72 (P 0x635d5752) (B 0x52 84 (P 0x5e5d5851) (K 0x645d4c)))),(B 0x4f3734302d2b28 60 (B 0x6c67645e5b58554c4946403d3c3a31 96 (P 0x4527) (P 0x4b48)) (B 0 96 (P 0x4b494846452e2a) (P 0x6c5e5b5a4e4842403f39363327)))]

theorem checkHp1_m25_54_102 : checkKAll (-25) (131) 54 102 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 102)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_102 = true := by rfl

def hp1Cert_m25_54_105 : List CertTree :=
[(B 0x4e43423f3c 72 (P 0x6c635b5a5754514b45) (B 0 84 (P 0x908d845e5d575451) (B 0x635d5a5788855e 96 (P 0x6a6961) (B 0x61 60 (P 0x6440) (P 0x6c6a))))),(B 0x4b49 57 (P 0x5855524f4e4c) (B 0x554f4e4c 72 (P 0x51) (P 0x5b5251))),(B 0x37 60 (P 0x585754514b) (B 0x9069615b4b43403c 57 (P 0x555452514f4c453a) (P 0x5854525145423a))),(B 0x6137 57 (P 0x675754514f4e39) (P 0x6a6966514c4943403a)),(B 0x3c372e2b 57 (B 0x6a4f4e4843422d 60 (P 0x45) (P 0x45)) (B 0x43403a 60 (P 0x544645423930) (B 0x6964615a4e4530 72 (P 0x5442) (P 0x5d5b524b4933)))),(B 0x4f4e4b49 72 (P 0x575451) (P 0x63615851)),(B 0x4e43423f3c 72 (P 0x5d5a5754514945) (B 0x4f49 84 (P 0x575554514c) (B 0x665855524c 96 (P 0x6c6961) (B 0x61 99 (P 0x6a48) (P 0x7567)))))]

theorem checkHp1_m25_54_105 : checkKAll (-25) (134) 54 105 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 105)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 105)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_105 = true := by rfl

def hp1Cert_m25_54_117 : List CertTree :=
[(P 0x57514e4b),(B 0x3f3c3633302d2b 105 (B 0 84 (B 0x514e4b4543 102 (P 0x5b5a544631) (P 0x6954403d31)) (B 0x4643 102 (B 0x31 96 (P 0x8d8b6463615d5a4b40) (P 0x64615b5a54524037)) (B 0x584e403d31 96 (P 0x544f4c4b37) (B 0x4937 72 (P 0x554f3a) (B 0x8e61 99 (P 0x575134) (X 0x5551 LeafCert.inExtraK0)))))) (B 0x4b402e 96 (B 0x5a5245 102 (P 0x8563615b) (P 0x614e4c46)) (P 0x5b5a93908d8a6952))),(P 0x6c6a5a57514e4b4846453f),(P 0x514e4b43),(B 0x8869615d5a544e46453f 84 (P 0x664c43) (B 0x554c40 72 (P 0x49) D)),(P 0x6357514f4e4b4846453f),(B 0x4f 96 (P 0x856963615b5a) (B 0x5b4e4c 72 (B 0 99 (B 0 84 (X 0x63 (LeafCert.inExtraNotLoss 0x180030000000c000000000000 1 [(-52,1)])) (P 0x5857)) (P 0x4948)) (B 0 99 (P 0x4948) (B 0 84 (P 0x5857) (P 0x67666463))))),(B 0x4b464543423f 102 (P 0x4e4c3a) (B 0x4e 99 (P 0x644f) (B 0x5d514f 72 (P 0x573d) (P 0x5e5a583d))))]

theorem checkHp1_m25_54_117 : checkKAll (-25) (146) 54 117 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 117)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_117 = true := by rfl

def t_m25_54_120_0 : CertTree := (B 0x36302d2b24 105 (P 0x6a67635e5d5754514e4b4845423f3c33) (B 0x4e3c 72 (P 0x67635e5d5754514b4845423f33) (B 0 60 (B 0x33 96 (P 0x64585546403aa8a587614f4337) (B 0 102 (B 0x5b3f3a31 84 (P 0x67645e575451) (P 0x6964635e5452514b4340)) (B 0xb1695b55463f3a31 84 (P 0x8858544340) (P 0x6352514b4340)))) (B 0x5855524f4c4643403a34332e25 84 (P 0x544b) (P 0x674b)))))
theorem ct_m25_54_120_0 : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_54_120_0 = true := by rfl
def t_m25_54_120_1 : CertTree := (B 0x403a34 57 (P 0x3936) (B 0x55464336 105 D (B 0x493c 102 (B 0x54 72 (P 0x69645d4c3f) (B 0x4c3f 96 (P 0x6a5245) (P 0x6a6945))) (B 0x5b54 96 (B 0 72 (B 0x3f 84 (P 0x6a63574b) (P 0x5d5751)) (P 0x87694c453f)) (P 0x766945)))))
theorem ct_m25_54_120_1 : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_54_120_1 = true := by rfl
def t_m25_54_120_2 : CertTree := (B 0x613c34 57 (P 0x58554c4948464340) (B 0x4943 99 (P 0x55524c484642403d36) (B 0x4236 84 (B 0x46 96 (P 0x6a69644b45403f39) (X 0x645e524b4540 LeafCert.inExtraK0)) (P 0x635e58514c463f))))
theorem ct_m25_54_120_2 : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_54_120_2 = true := by rfl
def t_m25_54_120_3 : CertTree := (B 0x9466464340 57 (P 0x544f4b48) (P 0x88816764524b4948))
theorem ct_m25_54_120_3 : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) false t_m25_54_120_3 = true := by rfl
private abbrev v_m25_54_120_4 := verifyTree (-25) (149) 54 120 24 true (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) 
def t_m25_54_120_4l : CertTree := (P 0x826a695d5b)
theorem ct_m25_54_120_4l : v_m25_54_120_4 25 0x1000001000001000040000000000000 0x1200041001001000240000000000000 0x4200104324040200108000000000 0x4200104200000200108000000000 [(0x200000200000000100000000000,0),(0x4000004000000000008000000000,0),(0x100000000200000000000000,0)] t_m25_54_120_4l = true := by rfl
def t_m25_54_120_4r : CertTree := (B 0x827569665b 84 (P 0x46) (B 0x4b 57 (P 0x43) (K 0)))
theorem ct_m25_54_120_4r : v_m25_54_120_4 25 0x1000001000000000040000000000000 0x1200041001000000240000000000000 0x4200104324040200108000000000 0x4200104200000200108000000000 [(0x200000200000000100000000000,0),(0x4000004000000000008000000000,0),(0x100000000200000000000000,0)] t_m25_54_120_4r = true := by rfl
def t_m25_54_120_4 : CertTree := (B 0x614542 72 t_m25_54_120_4l t_m25_54_120_4r)
theorem ct_m25_54_120_4 : v_m25_54_120_4 26 0x1000001000000000040000000000000 0x1200041001001000240000000000000 0x4200104325060200108000000000 0x4200104000000200108000000000 [(0x4000004000000000008000000000,0),(0x100000000200000000000000,0),(0x200000000000000100000000000,0)] t_m25_54_120_4 = true :=
  verifyTree_B (Pr1 := 0x1000001000000000040000000000000) (Pc1 := 0x1200041001001000240000000000000) (rem1 := 0x4200104325060200108000000000) (m1 := 0x4200104000000200108000000000) (c1 := [(0x4000004000000000008000000000,0),(0x100000000200000000000000,0),(0x200000000000000100000000000,0)]) (r2 := 0x4200104324040200108000000000) (m2 := 0x4200104200000200108000000000) (c2 := [(0x200000200000000100000000000,0),(0x4000004000000000008000000000,0),(0x100000000200000000000000,0)]) rfl rfl rfl ct_m25_54_120_4l ct_m25_54_120_4r
theorem ct_m25_54_120_4_k : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_54_120_4 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000001000000000040000000000000) (Pc2 := 0x1200041001001000240000000000000) (r2 := 0xb04a0010c325060a0c908940000000) (m2 := 0) (c2 := []) (r3 := 0x4200104325060200108000000000) (m3 := 0x4200104000000200108000000000) (c3 := [(0x4000004000000000008000000000,0),(0x100000000200000000000000,0),(0x200000000000000100000000000,0)]) rfl rfl rfl ct_m25_54_120_4
def t_m25_54_120_5 : CertTree := (B 0x3c36 72 (B 0x429a614f4e3a 84 (P 0x585754514b3d) (P 0x5452514643403d)) (B 0x4f3a 96 (B 0x69615b524e42403f 57 (P 0x635545) (P 0x4537)) (B 0x63554845429a8b615a40 57 (P 0x37) (P 0x4946))))
theorem ct_m25_54_120_5 : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_54_120_5 = true := by rfl
private abbrev v_m25_54_120_6 := verifyTree (-25) (149) 54 120 18 true (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) 
def t_m25_54_120_6l : CertTree := (P 0x58544f4c4948464340)
theorem ct_m25_54_120_6l : v_m25_54_120_6 25 0x1000040000000000240000000000000 0x1200049001000000240000000000000 0x20420110c305860204108100000000 0x204200000000000004108100000000 [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)] t_m25_54_120_6l = true :=
  verifyTree_P (Pr1 := 0x1200040000000000240000000000000) (Pc1 := 0x1200049001000000240000000000000) (rem1 := 0x420100c305860000108000000000) (m1 := 0x4200000000000000108000000000) (c1 := [(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) (m2 := 0) (c2 := []) rfl rfl
def t_m25_54_120_6rl : CertTree := (P 0x42403d36)
theorem ct_m25_54_120_6rl : v_m25_54_120_6 24 0x1000048000000000040000000000000 0x1000049001000000040000000000000 0x20420010c304800204108100000000 0x204200000000000004108100000000 [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)] t_m25_54_120_6rl = true := by rfl
def t_m25_54_120_6rrl : CertTree := (B 0x75695745403f39 84 (P 0x46) (K 0x4b))
theorem ct_m25_54_120_6rrl : v_m25_54_120_6 23 0x1000041000000000040000000000000 0x1000041001000000040000000000000 0x20420010c304000204108100000000 0x204200000000000004108100000000 [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)] t_m25_54_120_6rrl = true := by rfl
def t_m25_54_120_6rrr : CertTree := (B 0x9a64635240 84 (P 0x514c4b46) (K 0x584c4b))
theorem ct_m25_54_120_6rrr : v_m25_54_120_6 23 0x1000040000000000040000000000000 0x1000040001000000040000000000000 0x20420010c304000204108100000000 0x204200000000000004108100000000 [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)] t_m25_54_120_6rrr = true := by rfl
def t_m25_54_120_6rr : CertTree := (B 0x48 96 t_m25_54_120_6rrl t_m25_54_120_6rrr)
theorem ct_m25_54_120_6rr : v_m25_54_120_6 24 0x1000040000000000040000000000000 0x1000041001000000040000000000000 0x20420010c304800204108100000000 0x204200000000000004108100000000 [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)] t_m25_54_120_6rr = true :=
  verifyTree_B (Pr1 := 0x1000040000000000040000000000000) (Pc1 := 0x1000041001000000040000000000000) (rem1 := 0x20420010c304800204108100000000) (m1 := 0x204200000000000004108100000000) (c1 := [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) (r2 := 0x20420010c304000204108100000000) (m2 := 0x204200000000000004108100000000) (c2 := [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) rfl rfl rfl ct_m25_54_120_6rrl ct_m25_54_120_6rrr
def t_m25_54_120_6r : CertTree := (B 0x85614943 99 t_m25_54_120_6rl t_m25_54_120_6rr)
theorem ct_m25_54_120_6r : v_m25_54_120_6 25 0x1000040000000000040000000000000 0x1200049001000000040000000000000 0x20420110c305860204108100000000 0x204200000000000004108100000000 [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)] t_m25_54_120_6r = true :=
  verifyTree_B (Pr1 := 0x1000040000000000040000000000000) (Pc1 := 0x1000049001000000040000000000000) (rem1 := 0x20420110c305860204108100000000) (m1 := 0x204200000000000004108100000000) (c1 := [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) (r2 := 0x20420010c304800204108100000000) (m2 := 0x204200000000000004108100000000) (c2 := [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) rfl rfl rfl ct_m25_54_120_6rl ct_m25_54_120_6rr
def t_m25_54_120_6 : CertTree := (B 0x3c34 57 t_m25_54_120_6l t_m25_54_120_6r)
theorem ct_m25_54_120_6 : v_m25_54_120_6 26 0x1000040000000000040000000000000 0x1200049001000000240000000000000 0x20420110c305860a0c108100000000 0x204200000000000004108100000000 [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)] t_m25_54_120_6 = true :=
  verifyTree_B (Pr1 := 0x1000040000000000040000000000000) (Pc1 := 0x1200049001000000240000000000000) (rem1 := 0x20420110c305860a0c108100000000) (m1 := 0x204200000000000004108100000000) (c1 := [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) (r2 := 0x20420110c305860204108100000000) (m2 := 0x204200000000000004108100000000) (c2 := [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) rfl rfl rfl ct_m25_54_120_6l ct_m25_54_120_6r
theorem ct_m25_54_120_6_k : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_54_120_6 = true :=
  checkOneKTree_of_verify (Pr2 := 0x1000040000000000040000000000000) (Pc2 := 0x1200049001000000240000000000000) (r2 := 0xb04a0110c305860a0c908940000000) (m2 := 0) (c2 := []) (r3 := 0x20420110c305860a0c108100000000) (m3 := 0x204200000000000004108100000000) (c3 := [(0x200000000000000000000100000000,0x4000000000000),(0x200000000000000100000000000,0),(0x4000000000000000008000000000,0)]) rfl rfl rfl ct_m25_54_120_6
def t_m25_54_120_7 : CertTree := (B 0x43403c3a3734 57 D (B 0x55 96 (P 0x4e4b39) (B 0x826964524b 99 (P 0x4e36) (B 0x58904e 84 (P 0x45) (P 0x543f)))))
theorem ct_m25_54_120_7 : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 105 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_54_120_7 = true := by rfl
def t_m25_54_120_8 : CertTree := (B 0x36302d2b24 72 (P 0x6763615d5754514e4b4845423f3c33) (B 0 105 (P 0x615e5d5754514e4b4845423f3c33) (B 0 60 (P 0x6958524f4c494643403c3a342e25) (B 0x3c3328 96 (P 0x6a69615d5754514e4b45423f37) (B 0x6137 102 (P 0x5b514e4b48454342403f3a31) (B 0x523f3a 99 (P 0x3d34) (P 0x674e968e88855e5a4842)))))))
theorem ct_m25_54_120_8 : checkOneKTree (-25) (149) 54 120 0x1200249001001001240000000000000 0x1000000000000000040000000000000 0xb04a0110c325860a0c908940000000 117 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) true t_m25_54_120_8 = true := by rfl
def hp1Cert_m25_54_120 : List CertTree := [t_m25_54_120_0,t_m25_54_120_1,t_m25_54_120_2,t_m25_54_120_3,t_m25_54_120_4,t_m25_54_120_5,t_m25_54_120_6,t_m25_54_120_7,t_m25_54_120_8]

theorem checkHp1_m25_54_120 : checkKAll (-25) (149) 54 120 (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 120)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_54_120 = true := by
  have hPc : (Nat.land 0x1200249001001001248048040000000 (rangeMask 54 120)) = 0x1200249001001001240000000000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) = 0x1000000000000000040000000000000 := by rfl
  have hRem : (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 120)) (-25))))) = 0xb04a0110c325860a0c908940000000 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m25_54_120
  refine checkKAll_of_dirs (cs1 := [t_m25_54_120_4,t_m25_54_120_5,t_m25_54_120_6,t_m25_54_120_7,t_m25_54_120_8]) (aBits := [57,60,72,84]) (bBits := [96,99,102,105,117]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m25_54_120_0 ?_; refine checkKDirList_cons_tree ct_m25_54_120_1 ?_; refine checkKDirList_cons_tree ct_m25_54_120_2 ?_; refine checkKDirList_cons_tree ct_m25_54_120_3 ?_; rfl
  · refine checkKDirList_cons_tree ct_m25_54_120_4_k ?_; refine checkKDirList_cons_tree ct_m25_54_120_5 ?_; refine checkKDirList_cons_tree ct_m25_54_120_6_k ?_; refine checkKDirList_cons_tree ct_m25_54_120_7 ?_; refine checkKDirList_cons_tree ct_m25_54_120_8 ?_; rfl

def hp0Cert_m25_54 : List (List CertTree) := [hp1Cert_m25_54_60,hp1Cert_m25_54_72,hp1Cert_m25_54_84,hp1Cert_m25_54_96,hp1Cert_m25_54_99,hp1Cert_m25_54_102,hp1Cert_m25_54_105,hp1Cert_m25_54_117,hp1Cert_m25_54_120]

theorem checkHp0_m25_54 : checkHp0Cert (-25) 0x1200249001001001248048040000000 54 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [57,60,72,84,96,99,102,105,117,120] hp0Cert_m25_54 = true := by
  unfold hp0Cert_m25_54
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_54_120 ?_
  rfl

def hp1Cert_m25_57_60 : List CertTree :=
[]

theorem checkHp1_m25_57_60 : checkKAll (-25) (92) 57 60 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 60)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 60)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 60)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_60 = true := by rfl

def hp1Cert_m25_57_72 : List CertTree :=
[(P 0x55)]

theorem checkHp1_m25_57_72 : checkKAll (-25) (104) 57 72 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 72)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 72)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 72)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_72 = true := by rfl

def hp1Cert_m25_57_84 : List CertTree :=
[(P 0x69635b5a5857555452514e4c494846454342403d3a3936),(K 0x64635e5b57545251)]

theorem checkHp1_m25_57_84 : checkKAll (-25) (116) 57 84 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 84)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 84)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_84 = true := by rfl

def hp1Cert_m25_57_96 : List CertTree :=
[(P 0x6a695e5a52514e4c49454342403d3a3736312e2b2a),(B 0x584c9c695a55514f454342403a3736 72 (P 0x3f3c33) (P 0x3f3c33))]

theorem checkHp1_m25_57_96 : checkKAll (-25) (128) 57 96 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 96)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 96)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 96)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_96 = true := by rfl

def hp1Cert_m25_57_99 : List CertTree :=
[(P 0x8b5b8d816c6a69615e5a524f49484543403d3a393431302e2b),(B 0x67855d52514e494643423f3a3934 60 (P 0x5a4f) (K 0x6664635b)),(B 0x9c855e5d52514946433f3a3934 60 (P 0x5a4f36) (K 0x676664635b4b4845)),(B 0x908d6a69615e5a524f4b4543424039363433302a 72 D (P 0x6657))]

theorem checkHp1_m25_57_99 : checkKAll (-25) (131) 57 99 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 99)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 99)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_99 = true := by rfl

def hp1Cert_m25_57_102 : List CertTree :=
[(B 0x524e464543423f 96 (P 0x6c69615b5a4f48) (P 0x675b58554f4c494840)),(P 0x635e54524f4e4643),(B 0x5d5552514f4946433f3a 60 (P 0x58544c4845) (K 0x5b544c4b4845423d39)),(B 0x69615a554f4e493c3a 84 (P 0x54) (P 0x5d)),(P 0x6766635791856c5e524e464543423f)]

theorem checkHp1_m25_57_102 : checkKAll (-25) (134) 57 102 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 102)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 102)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_102 = true := by rfl

def hp1Cert_m25_57_105 : List CertTree :=
[(P 0x635d5a575554514b48),(P 0x6c646361514c4b4842),(P 0x84826c66635e5d58514f4c48423f3c),(B 0x4b48423f3c3733 60 (P 0x615d5a57514e403a31) (B 0x8863615d5a5754 72 (P 0x403d34) (P 0x676655463d))),(B 0x48423f3c39332d 72 (B 0x34 60 (P 0x7e6c66635d5754514e31) (B 0 96 (P 0x5d5b5a57544f4b37) (B 0x8d87846a6461514b3d372e 84 (P 0x57) (P 0x5d)))) (B 0x433734 84 (B 0x513a 60 (P 0x6c635e5d5849463d31) (P 0x5d5857524c49403d)) (P 0x4f938e6c67635d3d3a))),(P 0x635a575554514b48)]

theorem checkHp1_m25_57_105 : checkKAll (-25) (137) 57 105 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 105)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (peelOutside (137) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 105)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_105 = true := by rfl

def hp1Cert_m25_57_117 : List CertTree :=
[(B 0x55524f4c4946433d3a393736313028 96 (P 0x48) (P 0x695e5b5848)),(P 0x585797948e88855e4e4948433f),(P 0x5754524e4b48),(B 0x9f615a5748454240 72 (P 0x4c49463f) (P 0x54514f4e49463f)),(P 0x756c5e52484643),(B 0x4e4948433f 84 (P 0x5754514b464542) (P 0x947b6a675b584b46)),(P 0x66635e5d5a57514e4b4845423f39363330)]

theorem checkHp1_m25_57_117 : checkKAll (-25) (149) 57 117 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 117)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 117)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_117 = true := by rfl

def hp1Cert_m25_57_120 : List CertTree :=
[(P 0x675b5855524f4e4c4946433d3c393734),(B 0x4f4c4943423d3734 84 (P 0x3f) (B 0x615e 99 (P 0x4e4839) (P 0x63524839))),(P 0x6a6463),(B 0x694943423d 60 (P 0x554e4c) (P 0x6a5e5b5a4f4c)),(B 0x4e4943423d 60 D (P 0x4c45)),(B 0x4f4943 72 D (B 0x52 60 (P 0x5855) (P 0x5855))),(B 0x4f4c49433d3734 84 (P 0x3f) (B 0x615e 99 (P 0x4e4839) (P 0x976758524839))),(P 0x4f4e4c3634)]

theorem checkHp1_m25_57_120 : checkKAll (-25) (152) 57 120 (Nat.land 0x1200249001001001248048040000000 (rangeMask 57 120)) (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (peelOutside (152) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (shiftMask (Nat.lor (Nat.shiftLeft 1 57) (Nat.shiftLeft 1 120)) (-25))))) (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) hp1Cert_m25_57_120 = true := by rfl

def hp0Cert_m25_57 : List (List CertTree) := [hp1Cert_m25_57_60,hp1Cert_m25_57_72,hp1Cert_m25_57_84,hp1Cert_m25_57_96,hp1Cert_m25_57_99,hp1Cert_m25_57_102,hp1Cert_m25_57_105,hp1Cert_m25_57_117,hp1Cert_m25_57_120]

theorem checkHp0_m25_57 : checkHp0Cert (-25) 0x1200249001001001248048040000000 57 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [60,72,84,96,99,102,105,117,120] hp0Cert_m25_57 = true := by
  unfold hp0Cert_m25_57
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_84 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_105 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_117 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m25_57_120 ?_
  rfl

def hp0Cert_m25_60 : List (List CertTree) :=
[[],[],[(P 0x826a696664635e5b5a585452514f4645403f3d3a393736),(P 0x826a696664635e5b5a585452514f484645403f3d3a393736)],[(B 0x976a69615a574f4e494846403d3c34 84 (P 0x514b4536) (P 0x3f36)),(P 0x645e5d5b58575554514f4b494846453f3d3c),(B 0x8a615e5a524b4846454239 72 (P 0x58575149) (P 0x6966585149))],[(P 0x7c6966615554524f4e4c46403f),(P 0x6a67665e5d58575554524b49464342403f3d3c),(B 0x5a55544e4b4945423f3d3937333130 72 (P 0x635d5134) (B 0 84 (P 0x756a635e5d573a) (P 0x64635d5846403a))),(P 0x6c66635d5755544e4b)],[(B 0x5e93876463615d5a57514f4b484542403c37 84 (P 0x3a) (P 0x493d)),(P 0x69675e5b58555452514f4b4945),(B 0x69615d5a54514b4542403f3c3730 72 (P 0x6c63554f31) (B 0x665b58524f4931 84 (P 0x3a) (K 0))),(B 0x67615b5855524f4c494643 96 D (P 0x6a45)),(B 0x4e3f3c302d2a 96 (B 0x6a696663615d5a54514b454237 99 (P 0x342b) (P 0x7b756c55)) (B 0x694b372e 99 (P 0x6358575552494645434240342b) (B 0x4542 72 (P 0x573a34) (B 0x66888567559c995a524f4c31 84 (X 0x43 LeafCert.inExtraK0) (P 0x5843)))))],[(P 0x544f4e4c),(B 0x4f4c46 72 (P 0x51) (P 0x5b585551)),(B 0x4e 96 (P 0x6963615b5a) (P 0x635b5a))],[(B 0x4845423f3c 99 (P 0x514f4c3d) (B 0x51 102 (B 0x8e695d574e3a 105 (P 0x464337) (B 0x4337 84 (B 0 96 (P 0x40) (P 0x4c)) (P 0x58))) (P 0x847b645d4e3a))),(P 0x52514e4c494846454342),(P 0x52514e4c4946454342),(P 0x5552514e4c49),(B 0x55514e49464543423c 84 (P 0x5e5d58) (B 0x8e5d58 96 (B 0x40 99 D (X 0 LeafCert.inExtraK0)) (P 0x4c40))),(P 0x615d5a5548464543423c),(P 0x4f)]]

theorem checkHp0_m25_60 : checkHp0Cert (-25) 0x1200249001001001248048040000000 60 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [72,84,96,99,102,105,117,120] hp0Cert_m25_60 = true := by rfl

def hp0Cert_m25_72 : List (List CertTree) :=
[[],[],[(X 0x6764635d5b57555452514f4b484240 (LeafCert.neither [39,54] [(66,[(-45,-1)])] [39,54] [[(39,1),(51,1),(66,1),(80,1),(92,1),(107,1)],[(54,1),(65,1),(66,1),(77,1),(81,1),(92,1)]] 0x800100100040008008000000000 1 [(-45,4)])),(P 0x6c696663615a575452514f3c3a3937)],[(K 0x6a64635e5d5b5a57555452514b4948464543),(B 0x5554524f4e4c4946 84 (P 0x64635e5d5851) (P 0x645d58574b)),(B 0x514e423a36 96 (P 0x61585754524f403f3c37) (B 0x726a696664635a5754524f48453f39 84 (X 0x46 LeafCert.inExtraK0) (P 0x5546)))],[(P 0x6663615b5a574543423d),(P 0x615b58),(B 0x69665a575451 84 (P 0x5e55) (P 0x6a5e))],[(P 0x66635e5d5a5754514e4b48),(P 0x58575554),(P 0x5a585552),(B 0x4e 84 (P 0x635b5a57514b) (P 0x85827f635e5b4b)),(P 0x66635e5d5a57514e4b48)],[(B 0x5e5b58524c464340 105 D (B 0x615442 102 (P 0x45) (B 0x5d 96 (B 0x4b 99 D (X 0 LeafCert.inExtraK0)) (P 0x574b)))),(P 0x5b52514f4e4c49),(P 0x585751),(B 0x5e43 102 (P 0x4645) (P 0x665d918b8278695451)),(B 0x4e4b48423f3d3c 84 (P 0x5e58555452464340) (B 0x8854 99 (P 0x6766615a57) (P 0x619f827f7b6c)))]]

theorem checkHp0_m25_72 : checkHp0Cert (-25) 0x1200249001001001248048040000000 72 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [84,96,99,102,105,117,120] hp0Cert_m25_72 = true := by rfl

def hp0Cert_m25_84 : List (List CertTree) :=
[[],[(P 0x8a81756a69676663615e5d5b5755524b48464542)],[(X 0x698e7c766c645e5b585755544f4c4946 LeafCert.inExtraK0),(P 0x7e7b75726c6a695d5a578e7666544e46)],[(P 0x635b5a5855),(B 0x6763 96 (P 0x64) (P 0x61)),(B 0x6654514643 99 (P 0x7e726c6a635e5d574e4c) (P 0x5e5d5a574c45))],[(P 0x6c6a63615d5a5452514e4b),(P 0x5d5b584f),(P 0x5d5b584f4e),(P 0x6a63615d5a5452514e4b)],[(P 0x5e58),(P 0x5d),(P 0x5d),(P 0x615e58545251)]]

theorem checkHp0_m25_84 : checkHp0Cert (-25) 0x1200249001001001248048040000000 84 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [96,99,102,105,117,120] hp0Cert_m25_84 = true := by rfl

def hp0Cert_m25_96 : List (List CertTree) :=
[[],[],[(P 0x8481786c6a6966645e5d52514e),(P 0x6967665e5a584f4e)],[(P 0x726a6964635a5754)],[(P 0x75726c6a695d5a57514e),(B 0x6964635752 99 D (B 0 105 D (K 0))),(P 0x6f6c69615d5754),(P 0x75726f6c695a57514e)]]

theorem checkHp0_m25_96 : checkHp0Cert (-25) 0x1200249001001001248048040000000 96 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [99,102,105,117,120] hp0Cert_m25_96 = true := by rfl

def hp0Cert_m25_99 : List (List CertTree) :=
[[],[],[(P 0x78726c6a6664635d5a54),(P 0x61)],[]]

theorem checkHp0_m25_99 : checkHp0Cert (-25) 0x1200249001001001248048040000000 99 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [102,105,117,120] hp0Cert_m25_99 = true := by rfl

def hp0Cert_m25_102 : List (List CertTree) :=
[[],[],[(P 0x5e5d),(P 0x67615d)]]

theorem checkHp0_m25_102 : checkHp0Cert (-25) 0x1200249001001001248048040000000 102 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [105,117,120] hp0Cert_m25_102 = true := by rfl

def hp0Cert_m25_105 : List (List CertTree) :=
[[(P 0x69615e5b5857)]]

theorem checkHp0_m25_105 : checkHp0Cert (-25) 0x1200249001001001248048040000000 105 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [117,120] hp0Cert_m25_105 = true := by rfl

def hp0Cert_m25_117 : List (List CertTree) :=
[[]]

theorem checkHp0_m25_117 : checkHp0Cert (-25) 0x1200249001001001248048040000000 117 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [120] hp0Cert_m25_117 = true := by rfl

def hp0Cert_m25_120 : List (List CertTree) :=
[]

theorem checkHp0_m25_120 : checkHp0Cert (-25) 0x1200249001001001248048040000000 120 (inExtraK0 (-25)) (inExtra (-25)) (inLoss (-25)) [] hp0Cert_m25_120 = true := by rfl

def hp0Cert_m24_26 : List (List CertTree) :=
[[(P 0x48453c3a39),(B 0x5dac664e3a3931302b2a2524211c1b1612 105 (P 0x4015) (B 0x866c5849433c1e 54 (P 0x22) (P 0x5b5148))),(P 0x4a3c3a343130),(P 0x8b5c5b55543a3734),(P 0x453f3c3a3937),(P 0x36),(P 0x49463d3c3a3931302e),(P 0x5d5c53514e4d463c3a383731302b2a28252421),(P 0x584e4943423c3a3937343130),(B 0x4d3ca9a6a36c5d4e44413e2a2928241e1c1612 54 (P 0x382e) (P 0x662e)),(P 0x3b3a39382c2b2a1a),(B 0x44bb9f905d594e38352a29242017120d0c 54 (P 0x2322) (P 0x634b483c302e2b2522))]]

theorem checkHp0_m24_26 : checkHp0Cert (-24) 0x1904201800204800844000824000000 26 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [29,35,50,54,59,71,74,81,95,96,105,110,116,119,120] hp0Cert_m24_26 = true := by rfl

def hp0Cert_m24_29 : List (List CertTree) :=
[[(P 0x825d4e4b4948453a36333130),(P 0x756c60514c423c3a3736),(P 0x42),(P 0x6b5748423c3a36333130),(P 0x4843413e3d3a),(P 0x4e4847403b3a383634),(P 0x534e48443b38363530)]]

theorem checkHp0_m24_29 : checkHp0Cert (-24) 0x1904201800204800844000824000000 29 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [35,50,54,59,71,74,81,95,96,105,110,116,119,120] hp0Cert_m24_29 = true := by rfl

def hp0Cert_m24_35 : List (List CertTree) :=
[[(B 0x7d6c5a4e48302e2d25211f 95 (P 0x504b494643423a343328) (P 0x896734a7554398524b28)),(P 0x41403b3a3330),(P 0x47403f34),(P 0x4443),(P 0x4443),(P 0x5d5c5753504e4d4c413a33302f2e2d),(B 0x7d6c5a4e4834302e25211f 71 (P 0x93756766524b493a3328) (B 0x88826b46ad9e4943423a33 95 (P 0x28) (P 0x4b))),(P 0x6c67625c585243a691877d664e4d4844413e3a323025211f1b),(P 0x4e484743403e3c3b3a382321),(P 0x63575349449f906c5d594e483a3835302e2921201c1b171612)]]

theorem checkHp0_m24_35 : checkHp0Cert (-24) 0x1904201800204800844000824000000 35 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [50,54,59,71,74,81,95,96,105,110,116,119,120] hp0Cert_m24_35 = true := by rfl

def hp0Cert_m24_50 : List (List CertTree) :=
[[(P 0x4a494847),(B 0x8f6c5d544e4842403d3c3a31302d2a 54 (P 0x41) (P 0x46)),(P 0x5251504e4c4b43423d3c3a37),(P 0x4543423e),(P 0x4b4943423c3a38),(B 0x9e97886c675f5d5a574e48423a34302e 54 (P 0x4731) (P 0x6b55)),(P 0x5a534e49484342413e3a3432302a29),(P 0x4e4d494847),(P 0x529063594e494844423c3a383735302e2a2925242120)]]

theorem checkHp0_m24_50 : checkHp0Cert (-24) 0x1904201800204800844000824000000 50 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [54,59,71,74,81,95,96,105,110,116,119,120] hp0Cert_m24_50 = true := by rfl

def hp0Cert_m24_54 : List (List CertTree) :=
[]

theorem checkHp0_m24_54 : checkHp0Cert (-24) 0x1904201800204800844000824000000 54 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [59,71,74,81,95,96,105,110,116,119,120] hp0Cert_m24_54 = true := by rfl

def hp0Cert_m24_59 : List (List CertTree) :=
[[(P 0x59574e4c4b494542403f3d3a),(P 0x56514e4b494846454342403d3a),(P 0x54514e4b),(P 0x514e),(P 0x56514e4b494846454342403d3a),(P 0x6655544e4b48454340),(P 0x3b3a),(P 0x514e35)]]

theorem checkHp0_m24_59 : checkHp0Cert (-24) 0x1904201800204800844000824000000 59 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [71,74,81,95,96,105,110,116,119,120] hp0Cert_m24_59 = true := by rfl

def hp0Cert_m24_71 : List (List CertTree) :=
[[(P 0x62575554514f4e4c4942403f3d3c3a),(P 0x4743423f3e),(P 0x5c5655524e4c4b43),(P 0x5a5853524e4c4b49433f3e),(P 0x3b3a),(P 0x63595753514e4c4b4944433f3c3b3a3835)]]

theorem checkHp0_m24_71 : checkHp0Cert (-24) 0x1904201800204800844000824000000 71 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [74,81,95,96,105,110,116,119,120] hp0Cert_m24_71 = true := by rfl

def hp0Cert_m24_74 : List (List CertTree) :=
[[(P 0x63605554514f4e),(P 0x4d4c),(P 0x52514f4e4c4846),(P 0x6654524f4e),(P 0x44)]]

theorem checkHp0_m24_74 : checkHp0Cert (-24) 0x1904201800204800844000824000000 74 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [81,95,96,105,110,116,119,120] hp0Cert_m24_74 = true := by rfl

def hp0Cert_m24_81 : List (List CertTree) :=
[[(P 0x5c58),(P 0x605856)]]

theorem checkHp0_m24_81 : checkHp0Cert (-24) 0x1904201800204800844000824000000 81 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [95,96,105,110,116,119,120] hp0Cert_m24_81 = true := by rfl

def hp0Cert_m24_95 : List (List CertTree) :=
[[(P 0x5a5857),(P 0x5a5857)]]

theorem checkHp0_m24_95 : checkHp0Cert (-24) 0x1904201800204800844000824000000 95 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [96,105,110,116,119,120] hp0Cert_m24_95 = true := by rfl

def hp0Cert_m24_96 : List (List CertTree) :=
[]

theorem checkHp0_m24_96 : checkHp0Cert (-24) 0x1904201800204800844000824000000 96 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [105,110,116,119,120] hp0Cert_m24_96 = true := by rfl

def hp0Cert_m24_105 : List (List CertTree) :=
[]

theorem checkHp0_m24_105 : checkHp0Cert (-24) 0x1904201800204800844000824000000 105 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [110,116,119,120] hp0Cert_m24_105 = true := by rfl

def hp0Cert_m24_110 : List (List CertTree) :=
[[]]

theorem checkHp0_m24_110 : checkHp0Cert (-24) 0x1904201800204800844000824000000 110 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [116,119,120] hp0Cert_m24_110 = true := by rfl

def hp0Cert_m24_116 : List (List CertTree) :=
[[]]

theorem checkHp0_m24_116 : checkHp0Cert (-24) 0x1904201800204800844000824000000 116 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [119,120] hp0Cert_m24_116 = true := by rfl

def hp0Cert_m24_119 : List (List CertTree) :=
[[]]

theorem checkHp0_m24_119 : checkHp0Cert (-24) 0x1904201800204800844000824000000 119 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [120] hp0Cert_m24_119 = true := by rfl

def hp0Cert_m24_120 : List (List CertTree) :=
[]

theorem checkHp0_m24_120 : checkHp0Cert (-24) 0x1904201800204800844000824000000 120 (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) [] hp0Cert_m24_120 = true := by rfl

def treeCert_m24 : List (List (List CertTree)) := [hp0Cert_m24_26,hp0Cert_m24_29,hp0Cert_m24_35,hp0Cert_m24_50,hp0Cert_m24_54,hp0Cert_m24_59,hp0Cert_m24_71,hp0Cert_m24_74,hp0Cert_m24_81,hp0Cert_m24_95,hp0Cert_m24_96,hp0Cert_m24_105,hp0Cert_m24_110,hp0Cert_m24_116,hp0Cert_m24_119,hp0Cert_m24_120]

theorem checkTree_m24 : checkForSCert (-24) (inExtraK0 (-24)) (inExtra (-24)) (inLoss (-24)) treeCert_m24 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-24 : Int))) = 0x1904201800204800844000824000000 := by rfl
  have hA : (Nat.land 0x1904201800204800844000824000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x1904201800204800844000824000000 = [26,29,35,50,54,59,71,74,81,95,96,105,110,116,119,120] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m24
  refine checkForSCertLoop_cons checkHp0_m24_26 ?_
  refine checkForSCertLoop_cons checkHp0_m24_29 ?_
  refine checkForSCertLoop_cons checkHp0_m24_35 ?_
  refine checkForSCertLoop_cons checkHp0_m24_50 ?_
  refine checkForSCertLoop_cons checkHp0_m24_54 ?_
  refine checkForSCertLoop_cons checkHp0_m24_59 ?_
  refine checkForSCertLoop_cons checkHp0_m24_71 ?_
  refine checkForSCertLoop_cons checkHp0_m24_74 ?_
  refine checkForSCertLoop_cons checkHp0_m24_81 ?_
  refine checkForSCertLoop_cons checkHp0_m24_95 ?_
  refine checkForSCertLoop_cons checkHp0_m24_96 ?_
  refine checkForSCertLoop_cons checkHp0_m24_105 ?_
  refine checkForSCertLoop_cons checkHp0_m24_110 ?_
  refine checkForSCertLoop_cons checkHp0_m24_116 ?_
  refine checkForSCertLoop_cons checkHp0_m24_119 ?_
  refine checkForSCertLoop_cons checkHp0_m24_120 ?_
  rfl

def hp1Cert_m22_24_39 : List CertTree :=
[]

theorem checkHp1_m22_24_39 : checkKAll (-22) (41) 24 39 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 39)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (peelOutside (41) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 39)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_39 = true := by rfl

def hp1Cert_m22_24_51 : List CertTree :=
[]

theorem checkHp1_m22_24_51 : checkKAll (-22) (53) 24 51 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 51)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (peelOutside (53) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 51)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_51 = true := by rfl

def hp1Cert_m22_24_54 : List CertTree :=
[]

theorem checkHp1_m22_24_54 : checkKAll (-22) (56) 24 54 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 54)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 54)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_54 = true := by rfl

def hp1Cert_m22_24_57 : List CertTree :=
[(P 0x605e5b5a55514f4e4c)]

theorem checkHp1_m22_24_57 : checkKAll (-22) (59) 24 57 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 57)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (peelOutside (59) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 57)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_57 = true := by rfl

def hp1Cert_m22_24_66 : List CertTree :=
[(P 0x5e5d5b58575554),(P 0x5e5d5b58575554),(P 0x5e5a5855),(P 0x5e5d5a55)]

theorem checkHp1_m22_24_66 : checkKAll (-22) (68) 24 66 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 66)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (peelOutside (68) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 66)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_66 = true := by rfl

def hp1Cert_m22_24_72 : List CertTree :=
[(P 0x58),(P 0x645b5a584f4e4c4b)]

theorem checkHp1_m22_24_72 : checkKAll (-22) (74) 24 72 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 72)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (peelOutside (74) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 72)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_72 = true := by rfl

def hp1Cert_m22_24_81 : List CertTree :=
[(P 0x6158574f4c49484645),(P 0x6158574f4c49484645),(P 0x8864615b584f4e4c4b4645)]

theorem checkHp1_m22_24_81 : checkKAll (-22) (83) 24 81 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 81)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (peelOutside (83) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 81)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_81 = true := by rfl

def hp1Cert_m22_24_87 : List CertTree :=
[(P 0x57),(B 0x5a554c49 39 D (P 0x7f6c)),(B 0x615b554f4c4b4945403f3c 51 (B 0x4e 39 D (B 0 54 (B 0 57 (B 0 66 D (B 0 72 D (K 0))) (P 0x51)) (P 0x57))) (P 0x644e))]

theorem checkHp1_m22_24_87 : checkKAll (-22) (89) 24 87 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 87)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (peelOutside (89) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 87)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_87 = true := by rfl

def hp1Cert_m22_24_96 : List CertTree :=
[(P 0x615e5b58524f4c49403d3a39373634),(P 0x8d5b90644e49),(P 0x6a665e5d584e49),(P 0x8b6c6961605a554b49),(P 0x6a665e5d584e49),(B 0x6458524c4640 39 D (P 0x6c5d4f)),(P 0x615e5b58524f4c49403d3a39373634),(B 0x523c373634 39 (B 0x4039 81 (P 0x9758554f494842) (P 0x5e58554f4c49423d)) (B 0 81 (P 0x5e58554f4c4942403d39) (B 0x39 72 (P 0x58554f4e4c494642) (B 0x42 51 (P 0x9794939164605b574e) (B 0x974e49 57 (B 0x6d61554f4b 54 (B 0 66 (K 0) (P 0x48)) (P 0x51)) (P 0x6d694f4b))))))]

theorem checkHp1_m22_24_96 : checkKAll (-22) (98) 24 96 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 96)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (peelOutside (98) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 96)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_96 = true := by rfl

def hp1Cert_m22_24_99 : List CertTree :=
[(B 0x4f43403a3431302b 81 (P 0x946c615b584c4b493d3936) (B 0 54 (B 0x5ea9494239 66 (P 0x97665754) (B 0x66 57 (P 0x4c453c) (B 0x6d4c 51 (P 0x5545) (B 0 72 (P 0x4636) (X 0 LeafCert.inExtraK0))))) (B 0xa95e42 72 (B 0x45a6a358514948 51 D (P 0x46)) (B 0x51 51 (P 0x6a5b584c49484636) (B 0x36 57 (P 0x675b5857544b39) (B 0x5b 66 (P 0x4948453c39) (X 0x45 (LeafCert.neither [51,66] [(50,[(-49,1)]),(35,[(-64,1),(-48,-1),(-34,-1)]),(5,[(-64,1)]),(21,[(-48,1)])] [51,66] [[(5,1),(35,-1),(50,1),(51,1),(81,-1),(96,1)],[(5,1),(21,1),(50,1),(65,-1),(66,1),(80,1),(81,-1),(96,1)]] 0 1 [(-64,1),(-49,-1),(-48,-2),(-34,-2)])))))))),(P 0x4b494642403f3d3a),(B 0x9a8d58575251403d3a 51 (P 0x48) (B 0x936760 66 (P 0x5a) (B 0x6a 57 D (K 0)))),(P 0x6d69665e5d5548),(P 0x6d69665e5d5548),(P 0x4b494642403f3d3a),(B 0x945a4b3d3a39 54 (P 0x4c494542) (P 0x886c61574942)),(B 0xa94c49403f3d373431302b 39 (P 0x4342) (B 0x2a 54 (P 0x5e5b585552) (B 0 81 (P 0x2d) (B 0x5839 51 (P 0x8b8581664e) (B 0x5b4e 66 (P 0x5148) (P 0x5e5d)))))),(B 0x8d615249403d3a37342e2b2a 87 D (B 0x3c30 57 (B 0x906c4b 39 D (B 0x5833 66 D (P 0x4e))) (P 0x6c584c4b)))]

theorem checkHp1_m22_24_99 : checkKAll (-22) (101) 24 99 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 99)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (peelOutside (101) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 99)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_99 = true := by rfl

def hp1Cert_m22_24_102 : List CertTree :=
[(B 0x5845 51 (P 0x644e) (P 0x4e4c)),(B 0 66 D (P 0x5755)),(P 0x4c46),(P 0x6a66605b5246),(P 0x4c46),(B 0x463a 57 (P 0x5d5b97908d6c5a52) (B 0x5a45 51 (B 0x66614f4c3f 39 D (B 0 54 (B 0 66 D (B 0 72 (K 0) (P 0x42))) (P 0x57))) (B 0x4c3f 66 (P 0x5d48) (B 0x94695d 39 (P 0x55) (P 0x5b57))))),(B 0x5845 51 (P 0x644e) (P 0x4e4c)),(B 0x524c46403a363431302e2d 39 (P 0x554b453f) (B 0 81 (P 0x48453f) (B 0x4f39 87 (P 0x423f) (B 0x4933 51 (B 0x553f 57 (P 0x5445) (P 0x5a4b)) (B 0x553f 66 (B 0x4e 54 (B 0 57 (P 0x45) (B 0 72 (K 0) (P 0x42))) (P 0x48)) (P 0x644e)))))),(B 0x3f3d3a36 96 (P 0x4948463c39) (B 0x39 39 (P 0x554f494643) (B 0 81 (P 0x97935a574b46) (B 0x494846 54 (P 0x5a4e4542) (B 0 51 (P 0x7c76674e) (B 0x4e4c 66 (P 0x5a45) (P 0x5e5d)))))))]

theorem checkHp1_m22_24_102 : checkKAll (-22) (104) 24 102 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 102)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (peelOutside (104) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 102)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_102 = true := by rfl

def hp1Cert_m22_24_117 : List CertTree :=
[(B 0x4946403d3a3734312e2b2a2522 51 (P 0x3f) (B 0 66 (P 0xa0908581766764) (B 0 96 (P 0x4c4b3c27) (B 0x4f27 72 (P 0x5e5b544c) (B 0 57 (P 0x605b4e) (B 0 99 (B 0x5b48b8a96d 81 (P 0x36) (P 0x45)) (P 0x6d6a5b4c24))))))),(P 0x40),(B 0x51403d39373431 57 (P 0x4e) (P 0x6d6733)),(B 0x40393734 66 (P 0x3c) (P 0x4e)),(P 0x40),(P 0x4b483d3937),(B 0x51403d39373431 57 (P 0x6c6a4c33) (P 0x4e33)),(B 0x403d3937342e2b2a 57 (P 0x6c615a4f4c) (B 0x614c 51 (P 0x665a453f2d) (B 0x46 66 (P 0x846d696455) (P 0x3c)))),(B 0x3d3734312b2a25 96 (B 0xa3a296908d61524027 66 (P 0x5749) (P 0x3c)) (B 0x403927 81 (P 0x615a4b48) (B 0x574f4836 39 (P 0x5b4c3a) (B 0x3a 66 (P 0x3c) (P 0x7f665e))))),(B 0x4946403d3a3734312e2b2a2522 51 (P 0x3f) (B 0 66 (P 0xa0908464) (B 0 96 (P 0x4c4b3c27) (B 0x4f27 72 (P 0x5e5b544c) (B 0 57 (P 0x605b4e) (B 0 54 (B 0x4c42 99 (P 0x3324) (P 0x5e24)) (P 0x6a8160)))))))]

theorem checkHp1_m22_24_117 : checkKAll (-22) (119) 24 117 (Nat.land 0x200049008201040248008001000000 (rangeMask 24 117)) (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 117)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 24) (Nat.shiftLeft 1 117)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_24_117 = true := by rfl

def hp0Cert_m22_24 : List (List CertTree) := [hp1Cert_m22_24_39,hp1Cert_m22_24_51,hp1Cert_m22_24_54,hp1Cert_m22_24_57,hp1Cert_m22_24_66,hp1Cert_m22_24_72,hp1Cert_m22_24_81,hp1Cert_m22_24_87,hp1Cert_m22_24_96,hp1Cert_m22_24_99,hp1Cert_m22_24_102,hp1Cert_m22_24_117]

theorem checkHp0_m22_24 : checkHp0Cert (-22) 0x200049008201040248008001000000 24 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [39,51,54,57,66,72,81,87,96,99,102,117] hp0Cert_m22_24 = true := by
  unfold hp0Cert_m22_24
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_39 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_54 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_57 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_66 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_81 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_96 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_24_117 ?_
  rfl

def hp1Cert_m22_39_99 : List CertTree :=
[(B 0x5d58514e4c494542 54 (P 0x48) (B 0x6443 66 (P 0x5b) (B 0x5b 57 (P 0x52) (B 0 72 D (B 0 81 (P 0x46) (K 0)))))),(B 0x433a3934 51 (B 0x7e6d66605b585752494540 57 D (B 0 66 (B 0 72 D (B 0 81 D (K 0))) (P 0x51))) (B 0x948d675240 57 (P 0x579a938b6d5e5a58) (B 0 81 (B 0x6d6c5e585749453d 66 D (P 0x4e)) (B 0x7e6d604533 72 (P 0x69665b4b) (B 0 66 (P 0x4e49463c) (X 0x514e LeafCert.inExtraK0)))))),(P 0x695b5a4f4c4b49484645433d3a393634),(P 0x51),(P 0x51),(P 0x574f4c4b49484645433d3a393634),(B 0x5d584e4c494542 54 (P 0x6954514843) (B 0x645143 66 (P 0x4f) (P 0x736c))),(B 0xa33c3634333027 54 (B 0x94524b454342 51 (B 0x67 81 (P 0x5857) (P 0x5857)) (P 0x9390847e673a)) (B 0x5243 81 (P 0x58549485614b4542) (B 0 57 (B 0x5e4f4ca5a2614b493d 72 D (P 0x51946c5a)) (B 0x94614b 87 (P 0x5e5754514542) (B 0x695842 72 (B 0x5a51 66 (P 0x54936d6a4c) (P 0x4e4c4946)) (P 0x6c675a51))))))]

theorem checkHp1_m22_39_99 : checkKAll (-22) (116) 39 99 (Nat.land 0x200049008201040248008001000000 (rangeMask 39 99)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (peelOutside (116) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 99)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_39_99 = true := by rfl

def hp1Cert_m22_39_102 : List CertTree :=
[(B 0x554f4c4943403d34312e2d2b28 54 (P 0x6c6a6967645e5b5848) (B 0 66 (P 0x6c6a696766645b5839) (B 0x39 87 (P 0x3024) (B 0x58 57 (P 0x66605b5a4e4527) (B 0x6c66605b4e 72 (B 0x6733 81 (K 0x3f2a) (K 0x3f2a)) (B 0x6733 81 (K 0x3f2a) (K 0x3f2a))))))),(B 0x6a675e5b58514f4c49484643403d393431 72 D (P 0x42)),(B 0x554f494643403d3934 66 (P 0x4e3c) (P 0x8e8884817e6645)),(B 0x645d5b574f4c494643403d3c393431 54 D (B 0x45 72 (K 0x3633) (K 0x3633))),(B 0x675d5b544f4c49484643403f3d393634 54 D (K 0)),(B 0x5e5b57554c49484643403d34312e2d2b 54 (P 0x69666058) (B 0x6958 66 (P 0x3c) (B 0x30 72 (K 0x4b3f33) (K 0x673633)))),(B 0x6a675e5b58554f4c494643403d393431 72 (P 0x42) (P 0x3f)),(B 0x4f4c4946433d 54 (P 0x55) (B 0 81 (P 0x55) (B 0x5e48 87 (P 0x51) (B 0x5842 66 (P 0x574e) (B 0x64 57 (P 0x665a) (P 0x5b5a)))))),(B 0x4c4946434034312e2b281f1c 96 (B 0x6d6c6a6764615e5b5855524f1e 66 (B 0x39 51 D (B 0 54 D (B 0 57 (B 0x605a 72 (P 0x4e) (P 0x54)) (P 0xbb605a)))) (P 0x5739)) (B 0x4f391b 54 (P 0x5548) (B 0 81 (P 0x5548) (B 0x5e48 66 (B 0x4e 72 (P 0x54) (P 0x54)) (P 0x64875b57)))))]

theorem checkHp1_m22_39_102 : checkKAll (-22) (119) 39 102 (Nat.land 0x200049008201040248008001000000 (rangeMask 39 102)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (peelOutside (119) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 102)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_39_102 = true := by rfl

def hp1Cert_m22_39_117 : List CertTree :=
[(B 0x464340 96 (B 0x5248 72 (B 0 57 (P 0x615a) (P 0x5b5a)) (P 0x60)) (P 0x67554948)),(B 0x4c494643403d3a393734 99 (P 0x5e5b584f) D),(B 0x4c4643403d3a393734 54 (P 0x5b584f49) D),(P 0x4b46),(P 0x8d726d58464340),(B 0x8d5246433d3a3937 81 (P 0x58574c49) (P 0x4b)),(B 0x4c4643403d3a393734 66 (P 0x493c) (P 0x816d66)),(B 0x4c494643403d3a393734 66 (P 0x4e) (B 0x58 72 (P 0x5e5b4f) (B 0x60 87 (P 0x4e3f) (P 0x4e3f))))]

theorem checkHp1_m22_39_117 : checkKAll (-22) (134) 39 117 (Nat.land 0x200049008201040248008001000000 (rangeMask 39 117)) (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 39) (Nat.shiftLeft 1 117)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_39_117 = true := by rfl

def hp0Cert_m22_39 : List (List CertTree) := [hp1Cert_m22_39_99,hp1Cert_m22_39_102,hp1Cert_m22_39_117]

theorem checkHp0_m22_39 : checkHp0Cert (-22) 0x200049008201040248008001000000 39 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [51,54,57,66,72,81,87,96,99,102,117] hp0Cert_m22_39 = true := by
  unfold hp0Cert_m22_39
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_39_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_39_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_39_117 ?_
  rfl

def hp1Cert_m22_51_99 : List CertTree :=
[(B 0x6a67645e5b5855524f4c46403d3a37342e2b28 57 (P 0x857f7c766d6c27) (P 0x887f6d6960483927)),(B 0x554c46403d3a3734312b28 54 (P 0x2a) (B 0x6d6a67645e5b58524f 81 (P 0x39) (B 0x66605d3f 66 (P 0x4830) (P 0x4b30)))),(B 0x3a3734 54 (P 0x605e5b9c936655524e4c48454339) (B 0x4e39 81 (P 0x90816c66605d575448453f3d33) (P 0x645e5755544f4c4948423f3d))),(P 0x6a7c6c64615d55514c4b464542403f3d3a37),(P 0x58877b6d6c665e5d544e4c4845423f),(B 0x3734 54 (B 0x524e4339 72 (P 0x786967665a51454036) (P 0x5d826967645b589f96604f40)) (B 0x4e39 81 (B 0x48423d33 72 (P 0x69676661605d544540) (B 0x8d6c6a676661605140 66 D (X 0 LeafCert.inExtraK0))) (B 0x58483d 66 (P 0x7c6766645e5a57544c493a30) (B 0x695e543a30 72 (P 0x5a55514c464542403c) (X 0x4c46424036 (LeafCert.neither [57] [(59,[(-52,-1),(-42,1),(-28,1),(-18,-1)]),(47,[(-52,-1),(-40,2),(-28,-1)]),(11,[(-40,-1)]),(21,[(-52,1),(-42,-1)]),(71,[(-52,-1)])] [57] [[(11,-1),(21,1),(47,-1),(57,1),(95,1),(105,-1),(107,1),(117,-1)]] 0 1 [(-52,-3),(-42,-3),(-40,5),(-28,-4)])))))),(B 0x6a67645e5b5855524f4c46403d3a3937342e2b2a28 57 (P 0x886c605a48) (P 0x27))]

theorem checkHp1_m22_51_99 : checkKAll (-22) (128) 51 99 (Nat.land 0x200049008201040248008001000000 (rangeMask 51 99)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (peelOutside (128) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 99)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_51_99 = true := by rfl

def hp1Cert_m22_51_102 : List CertTree :=
[(B 0x432d2b28 96 (B 0x5248423f36302a 57 (P 0x6a5e5b585549452e) (B 0x4531 81 (P 0x64605a5755544e) (B 0x87676157 66 (P 0x544e) (B 0xa26d66 72 (P 0x403d) (P 0x544e3d))))) (B 0 57 (B 0x975248423f36313027 81 (P 0x588d816c615a57) (B 0x615a57 72 (P 0x4e) (P 0x7e756d6c603d))) (B 0x726d67645e5b5855524f4c493d3a37312e 66 (P 0x4e48) (P 0x5748)))),(B 0x4946403f3a37 54 (P 0x5548) (B 0x81614f4c36 81 (B 0x826c664845 66 D (B 0 72 D (P 0x5d))) (P 0x88826a55978e6c))),(B 0x4e3f 57 (P 0x649c937f7c69665b5445423c) (B 0x5b42403c 54 (P 0x67605e5d57524948) (B 0x584f93605d3a 81 (B 0x645545 72 D (P 0x3d)) (B 0x82696455 72 (P 0x3d) (P 0x46))))),(B 0 57 (P 0x878281614b) (B 0x61554b40 66 (P 0x58514e493f3a37) (B 0x97604f905e5a544e49463a37 54 (P 0x39) (K 0x695d42)))),(B 0 66 (P 0x58514e493f3a37) (B 0x9164493a37 54 (P 0x88846a69615d4f4e4c39) (B 0x6a9d876d69675e5d58574c423d 57 D (K 0x4e)))),(B 0x4e3f 54 (P 0x48a2845e514943) (B 0x513a 57 (B 0x58937c665d5b5445403c 72 D (P 0x4c)) (B 0x584f93605b403c 72 (P 0x876c644c45) (B 0x9778695d4c 81 (P 0x4b) (K 0x55))))),(B 0x403f3a37 54 (P 0x55484342) (B 0x97817c66614c4b423936 72 (B 0x6c67 66 (P 0x5554) (B 0 87 (P 0x55) (P 0x4e49))) (P 0x6c675a55))),(B 0x342d2b28 57 (B 0x6d67645e5b58554f4c49403d3a3731 72 (P 0x856a66605d) (B 0x60 81 (P 0x3936) (B 0x573f36 96 (P 0x45) (P 0x48)))) (B 0 96 (P 0x4b4948452e2a) (B 0x9748423f3936333027 81 (B 0x8769605d5a57544e 72 (P 0x403d) (P 0x463d)) (B 0x57 72 (B 0x7c67615a55403d 66 D (P 0x463a)) (P 0x7e6a5d8e8b6764605a55403d)))))]

theorem checkHp1_m22_51_102 : checkKAll (-22) (131) 51 102 (Nat.land 0x200049008201040248008001000000 (rangeMask 51 102)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 102)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_51_102 = true := by rfl

def hp1Cert_m22_51_117 : List CertTree :=
[(P 0x57514e4b),(B 0x524b2e2d2b 99 (P 0x5497968e665751) (B 0x968d66514c 102 (P 0x55) D)),(B 0x463f 99 (B 0x7c6d5d5a5754514b483d 72 D (B 0 96 D (B 0 81 (P 0x58) (B 0 87 (X 0 (LeafCert.neitherK0 [(39,[(-48,-1),(-30,-1)])])) (P 0x49))))) D),(P 0x726c675b5a514c4b4645),(B 0x6c514c 66 (P 0x4645) D),(B 0x6c514c 66 (P 0x4645) D),(P 0x6d6c675b5a514c4b4645),(P 0x5d5a978e666057514b48463f),(B 0x463f 96 (P 0x7c6d6661524e4b45) (B 0 99 (B 0x5a978e6d5d54514b483d 72 D (B 0 81 (P 0x61) (B 0 87 (P 0x58) (P 0x49)))) (P 0x87605b514e4c3d)))]

theorem checkHp1_m22_51_117 : checkKAll (-22) (146) 51 117 (Nat.land 0x200049008201040248008001000000 (rangeMask 51 117)) (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (peelOutside (146) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 51) (Nat.shiftLeft 1 117)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_51_117 = true := by rfl

def hp0Cert_m22_51 : List (List CertTree) := [hp1Cert_m22_51_99,hp1Cert_m22_51_102,hp1Cert_m22_51_117]

theorem checkHp0_m22_51 : checkHp0Cert (-22) 0x200049008201040248008001000000 51 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [54,57,66,72,81,87,96,99,102,117] hp0Cert_m22_51 = true := by
  unfold hp0Cert_m22_51
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_51_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_51_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_51_117 ?_
  rfl

def hp1Cert_m22_54_99 : List CertTree :=
[(B 0x6d6c6a67615e5b58524f4c4943403d3a34312e2b 66 (P 0x54a36648) (B 0x66 72 (P 0x544e) (P 0x604e))),(B 0x433d3a393734 57 (P 0x7f7e7c6c6a696766615b55524c3c) (B 0x54975e938b665d55524e483c33 81 (P 0x42) (B 0x6c5b57 72 D (K 0)))),(B 0x93918d6758574643 57 D (P 0x6d6961605e5452)),(B 0x4643 57 (P 0x5a58524f4c4b48) (P 0x6d6c69616054524b48)),(B 0x8b675e584f9366433d3a393734 57 (P 0x483c) (B 0x5d5b5554524e453c33 72 D (B 0 81 D (K 0)))),(B 0x94524b45434239363433302a 66 (P 0x786a6967665d5754513a) (B 0x67663a 87 (P 0x37) (P 0x55514c)))]

theorem checkHp1_m22_54_99 : checkKAll (-22) (131) 54 99 (Nat.land 0x200049008201040248008001000000 (rangeMask 54 99)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (peelOutside (131) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 99)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_54_99 = true := by rfl

def hp1Cert_m22_54_102 : List CertTree :=
[(B 0x524543423f 96 (B 0x6148 72 (P 0x6664605754) (P 0x756d604c)) (P 0x675e5b58554f4c484640)),(B 0x46433a31 57 (P 0x66615a4e9467523d3c) (B 0x52483d3c 81 (P 0x5d54514f4e) (B 0x674f39 87 (P 0x4933) (B 0x51 72 (X 0x6c36 (LeafCert.inExtraNotLoss 0x808000020a08808000000000 1 [(-45,-1),(-43,3)])) (K 0x605e58544e4c4236))))),(B 0x645e4e4846433a 57 (P 0x5855) (B 0x7c6c66583d 81 (K 0x554f) (K 0x554f))),(B 0x8d69614c4b46433f3a 57 (P 0x5a575552513c) (K 0x575554525145423d)),(B 0x5b4c494643 57 (P 0x6c6a645e55524f48) (B 0x8b6d55524f48 72 D (P 0x5d4e))),(B 0x52433a 57 (P 0x4b) (B 0x554c4846403d 72 (B 0x60 66 (P 0x666458) (P 0x58544e3c)) (P 0x766d6c67616042))),(B 0x4543423f 96 (P 0x4b484640) (P 0x6d675248))]

theorem checkHp1_m22_54_102 : checkKAll (-22) (134) 54 102 (Nat.land 0x200049008201040248008001000000 (rangeMask 54 102)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (peelOutside (134) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 102)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_54_102 = true := by rfl

def hp1Cert_m22_54_117 : List CertTree :=
[(B 0x55524f4c4946433d393736313028 96 (P 0x48) (P 0x6a5e5b5848)),(P 0x6d6c66605d5a54514e4b4845423f39363330),(P 0x60968e8b67645d5a57524b45),(P 0x6c6a5b544e4b),(B 0x605248453f 72 (B 0x6c665d5742 81 (P 0x463d) (P 0x5446)) D),(B 0x66574843423f 81 (P 0x6958544b46) (P 0x5d584f4b46)),(B 0x484643 81 (P 0x514e) (B 0x584b 87 (P 0x906d605b4e) (B 0x5b4e 99 (B 0x514c 72 D (B 0 96 D (K 0))) (P 0x726d6051))))]

theorem checkHp1_m22_54_117 : checkKAll (-22) (149) 54 117 (Nat.land 0x200049008201040248008001000000 (rangeMask 54 117)) (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (peelOutside (149) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 54) (Nat.shiftLeft 1 117)) (-22))))) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) hp1Cert_m22_54_117 = true := by rfl

def hp0Cert_m22_54 : List (List CertTree) := [hp1Cert_m22_54_99,hp1Cert_m22_54_102,hp1Cert_m22_54_117]

theorem checkHp0_m22_54 : checkHp0Cert (-22) 0x200049008201040248008001000000 54 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [57,66,72,81,87,96,99,102,117] hp0Cert_m22_54 = true := by
  unfold hp0Cert_m22_54
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_54_99 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_54_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m22_54_117 ?_
  rfl

def hp0Cert_m22_57 : List (List CertTree) :=
[[(B 0x615246403d3431 72 (B 0x665b5593906c67604e36 81 (P 0x39) (P 0x48)) (B 0x67664e4c4836 81 (P 0x6c695d57544539) (B 0x55937f6d5e574f 87 (P 0x3f33) (K 0x513c)))),(P 0x61605b5a5852514e4946403d3c),(P 0x5b584b494846),(B 0x6661524946403d3c34 81 (P 0x5a4f39) (P 0x6d6a5d5a55544e4b48453f)),(B 0x614b48454239 66 (P 0x6c69665d57514e46) (B 0x6646 87 (B 0x695d5a5149 72 (B 0 81 (P 0x4f) (P 0x55)) (P 0x4c)) (P 0x6a6985827c6c5149)))],[(B 0x977f6661524e3c3a33 72 (B 0x6d6a6967605a544c4b42 81 (B 0 87 (K 0) (P 0x37)) (P 0x3d)) (P 0x57559f9c96938d67604c)),(B 0x87645a9166605452514e4542 81 (P 0x4946) (P 0x6d46)),(P 0x9c8884826d6c66605d57524948453f),(B 0x64968766605a54524f4e4542 81 (P 0x48) (P 0x6d4b)),(B 0x6661604b45423f393330 66 (B 0x4e3a 72 (B 0x6d6a69675a54 87 (P 0x7e6437) (P 0x4c)) (B 0 81 (P 0x40ab6d6a69675a543d) (P 0x8881726c675a3d))) (B 0x5a886c4e3a31 81 (B 0x6a49 72 (P 0x58403d) (B 0x673d 87 (P 0x554c) (P 0x37))) (P 0x816d6a69675849))),(P 0x665d5a5754524e4b)],[(B 0x524f4e4c46403f 99 (P 0x7f675e) (P 0x665e5d45)),(P 0x574f4e4c),(P 0x81675e584e4c46)]]

theorem checkHp0_m22_57 : checkHp0Cert (-22) 0x200049008201040248008001000000 57 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [66,72,81,87,96,99,102,117] hp0Cert_m22_57 = true := by rfl

def hp0Cert_m22_66 : List (List CertTree) :=
[[(B 0x67604e4c49463d3a3937 81 (P 0x5e5d58573f) (B 0x6661574b 87 (P 0x5e5d5b5551) (P 0x645d5551453c))),(B 0x5d5197696766605a554f4c4948463d 81 (P 0x3f) (K 0x5b)),(B 0x6661524c49463d3a393734 72 (B 0x60 81 (P 0x916c5b5a5748) (P 0x6d6c5754514e4b48)) (P 0x6d6c67604f4e36))],[(B 0x7e67604f4c494642403d3c3a37 87 (P 0x7b6c69645d4e) (B 0x6c5a 81 D (X 0x5b5445 (LeafCert.neither [51,29] [(65,[(-43,-1)])] [51,29] [[(51,1),(57,1),(59,1),(65,1),(87,1),(95,1)],[(29,1),(35,1),(65,1),(81,1),(87,1),(117,1)]] 0x808000020a08000000000000 1 [(-43,2)])))),(B 0x90816c695d544e 72 (P 0x605e5a58) (P 0x64605a584f)),(B 0x816c5d544e 72 (P 0x605e5a5855) (P 0x69605e5a584f4c)),(B 0x8e7c6c67666152423c3a37 81 (P 0x81786a695e5445) (P 0x81786a69886d5e5a4b)),(B 0x66463d3a3734 96 (B 0x616057523c39 72 (P 0x7875726c4f4e4c) (P 0x6754514f4e4c36)) (B 0x3c39 72 (B 0x605a574b 87 (P 0x696764544e) (B 0x64 81 (P 0x58554e3f) (X 0x8e8d886c675d55 LeafCert.inExtraK0))) (P 0x6967605d5a5754514f4e4c36)))],[(B 0x514e4b45403f 99 (P 0x7866605a574f49) (B 0x88825e4f49 102 (P 0x64) D)),(B 0x5d5a5554514e4b 99 (P 0x5b4c) D),(P 0x585554514f4e),(P 0x585554514f4e),(B 0x8866605a574e4b 81 (P 0x6a5d5b) (P 0x6a5d5b)),(B 0x5d5a5554514e4b 99 (B 0x4c 87 D (B 0 96 D (X 0 LeafCert.inExtraK0))) (P 0x604c))]]

theorem checkHp0_m22_66 : checkHp0Cert (-22) 0x200049008201040248008001000000 66 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [72,81,87,96,99,102,117] hp0Cert_m22_66 = true := by rfl

def hp0Cert_m22_72 : List (List CertTree) :=
[[(B 0x6c676661605d574b4645423f 87 (P 0x4e4340) (P 0x69645b58554f4940)),(P 0x6c67666461605e5d5a5855514f4e4b494543),(B 0x786c6a69665d5a575452514845423c39 81 (P 0x817e6761) (B 0x3d 87 (X 0x4c4943 LeafCert.inExtraK0) (K 0x554c4940)))],[(B 0x5491876d61605e574f4c49464240 87 (P 0x5d4e) (X 0 (LeafCert.neither [35,57] [(65,[(-28,-1)])] [35,57] [[(35,1),(44,1),(65,1),(87,1),(96,1),(117,1)],[(57,1),(65,1),(66,1),(74,1),(87,1),(95,1)]] 0x200001008000020000100800000000 1 [(-28,3)]))),(P 0x64605e5b),(B 0x5d5a5754 81 (P 0x6158) (P 0x6a615855))],[(B 0x61514e4b4542 99 (P 0x5b5552) (P 0x5b5549)),(B 0x645e54514e4b 99 (P 0x49) D),(P 0x5854),(B 0x826454514e4b 96 (P 0x554c) (B 0x4f4c 99 (P 0x49) (X 0 LeafCert.inExtraK0)))]]

theorem checkHp0_m22_72 : checkHp0Cert (-22) 0x200049008201040248008001000000 72 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [81,87,96,99,102,117] hp0Cert_m22_72 = true := by rfl

def hp0Cert_m22_81 : List (List CertTree) :=
[[(P 0x6c6a6661605d585554),(B 0x726d6c676661605d57524b484542 87 (X 0x55 LeafCert.inExtraK0) (P 0x4f))],[(P 0x6461605e5d5a58544f4e4c4b4946),(P 0x61605e5d524f4e4c4b4946),(B 0x665746 87 (P 0x7e7b75726d6c695d5a4b) (P 0x7e7b75726d6c605d5a916951))],[(B 0x6454514e 96 (P 0x6661) (B 0x827c67 99 (B 0 102 D (K 0)) (P 0x5e))),(P 0x5e5b5251),(P 0x5e5b52514e)]]

theorem checkHp0_m22_81 : checkHp0Cert (-22) 0x200049008201040248008001000000 81 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [87,96,99,102,117] hp0Cert_m22_81 = true := by rfl

def hp0Cert_m22_87 : List (List CertTree) :=
[[(P 0x555452514b49)],[(P 0x585552514f4e),(B 0x84817e7875726d6c69665d5a514e 96 (P 0x55) (P 0x4c))],[(P 0x6d756966615a5451)]]

theorem checkHp0_m22_87 : checkHp0Cert (-22) 0x200049008201040248008001000000 87 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [96,99,102,117] hp0Cert_m22_87 = true := by rfl

def hp0Cert_m22_96 : List (List CertTree) :=
[[],[],[(P 0x786d6c67605d5a5854),(P 0x676460)]]

theorem checkHp0_m22_96 : checkHp0Cert (-22) 0x200049008201040248008001000000 96 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [99,102,117] hp0Cert_m22_96 = true := by rfl

def hp0Cert_m22_99 : List (List CertTree) :=
[[],[]]

theorem checkHp0_m22_99 : checkHp0Cert (-22) 0x200049008201040248008001000000 99 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [102,117] hp0Cert_m22_99 = true := by rfl

def hp0Cert_m22_102 : List (List CertTree) :=
[[]]

theorem checkHp0_m22_102 : checkHp0Cert (-22) 0x200049008201040248008001000000 102 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [117] hp0Cert_m22_102 = true := by rfl

def hp0Cert_m22_117 : List (List CertTree) :=
[]

theorem checkHp0_m22_117 : checkHp0Cert (-22) 0x200049008201040248008001000000 117 (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) [] hp0Cert_m22_117 = true := by rfl

def treeCert_m22 : List (List (List CertTree)) := [hp0Cert_m22_24,hp0Cert_m22_39,hp0Cert_m22_51,hp0Cert_m22_54,hp0Cert_m22_57,hp0Cert_m22_66,hp0Cert_m22_72,hp0Cert_m22_81,hp0Cert_m22_87,hp0Cert_m22_96,hp0Cert_m22_99,hp0Cert_m22_102,hp0Cert_m22_117]

theorem checkTree_m22 : checkForSCert (-22) (inExtraK0 (-22)) (inExtra (-22)) (inLoss (-22)) treeCert_m22 = true := by
  have hgx : Nat.land maskU (shiftMask maskUA (-(-22 : Int))) = 0x200049008201040248008001000000 := by rfl
  have hA : (Nat.land 0x200049008201040248008001000000 maskA == 0) = false := by rfl
  have hbits : bitsOfFast 0x200049008201040248008001000000 = [24,39,51,54,57,66,72,81,87,96,99,102,117] := by rfl
  unfold checkForSCert; dsimp only; rw [hgx, hA, hbits]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold treeCert_m22
  refine checkForSCertLoop_cons checkHp0_m22_24 ?_
  refine checkForSCertLoop_cons checkHp0_m22_39 ?_
  refine checkForSCertLoop_cons checkHp0_m22_51 ?_
  refine checkForSCertLoop_cons checkHp0_m22_54 ?_
  refine checkForSCertLoop_cons checkHp0_m22_57 ?_
  refine checkForSCertLoop_cons checkHp0_m22_66 ?_
  refine checkForSCertLoop_cons checkHp0_m22_72 ?_
  refine checkForSCertLoop_cons checkHp0_m22_81 ?_
  refine checkForSCertLoop_cons checkHp0_m22_87 ?_
  refine checkForSCertLoop_cons checkHp0_m22_96 ?_
  refine checkForSCertLoop_cons checkHp0_m22_99 ?_
  refine checkForSCertLoop_cons checkHp0_m22_102 ?_
  refine checkForSCertLoop_cons checkHp0_m22_117 ?_
  rfl

def hp1Cert_m21_26_42 : List CertTree :=
[]

theorem checkHp1_m21_26_42 : checkKAll (-21) (47) 26 42 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 42)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (peelOutside (47) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 42)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_42 = true := by rfl

def hp1Cert_m21_26_50 : List CertTree :=
[]

theorem checkHp1_m21_26_50 : checkKAll (-21) (55) 26 50 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 50)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (peelOutside (55) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 50)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_50 = true := by rfl

def hp1Cert_m21_26_51 : List CertTree :=
[(P 0x63),(P 0x58575452)]

theorem checkHp1_m21_26_51 : checkKAll (-21) (56) 26 51 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 51)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (peelOutside (56) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 51)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_51 = true := by rfl

def hp1Cert_m21_26_60 : List CertTree :=
[(P 0x605d),(P 0x5e5d),(B 0x6a655d5c55 35 D (P 0x5b)),(P 0x605d)]

theorem checkHp1_m21_26_60 : checkKAll (-21) (65) 26 60 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 60)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (peelOutside (65) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 60)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_60 = true := by rfl

def hp1Cert_m21_26_65 : List CertTree :=
[(B 0x585756554f4d 42 (P 0x53) D),(B 0x6e6d5d564f4d4b 35 (P 0x6a55) (P 0x4c))]

theorem checkHp1_m21_26_65 : checkKAll (-21) (70) 26 65 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 65)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (peelOutside (70) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 65)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_65 = true := by rfl

def hp1Cert_m21_26_71 : List CertTree :=
[(P 0x5b57),(B 0x6d5952504f4c4b474645 51 (P 0x4d) (P 0x61)),(P 0x6a655d52504f4b),(P 0x6757)]

theorem checkHp1_m21_26_71 : checkKAll (-21) (76) 26 71 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 71)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (peelOutside (76) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 71)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_71 = true := by rfl

def hp1Cert_m21_26_72 : List CertTree :=
[(B 0x6357514f4e46 42 (P 0x4c) (B 0x5b58 60 (P 0x5a48) D)),(P 0x5a57514f4e),(P 0x5e5d5b514f4e),(B 0x6357564f46 35 (B 0x514e45 42 (P 0x53) (B 0x58 60 (P 0x48) D)) (P 0x6c67514e45)),(P 0x698e8c6d6b6857545250473f)]

theorem checkHp1_m21_26_72 : checkKAll (-21) (77) 26 72 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 72)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (peelOutside (77) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 72)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_72 = true := by rfl

def hp1Cert_m21_26_80 : List CertTree :=
[(P 0x58433e),(B 0x504f4b494746453e 50 D (B 0x524c 51 (P 0x6151) (B 0x51 42 (P 0x44) (B 0 60 (P 0x48) D)))),(P 0x5d5c57524c4948),(P 0x59564b49),(P 0x5e57564c4948),(P 0x7c6852504f4c4b494746453e),(B 0x5049473f3e 35 (B 0x60514e4645 65 D (B 0x635b 42 (P 0x44) (B 0 60 (P 0x48) D))) (P 0x625d4f4645))]

theorem checkHp1_m21_26_80 : checkKAll (-21) (85) 26 80 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 80)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (peelOutside (85) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 80)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_80 = true := by rfl

def hp1Cert_m21_26_86 : List CertTree :=
[(B 0x66514846453c38 35 D (P 0x3d3a)),(B 0x4a45414038 32 D (B 0x4b 71 D (B 0x433d 50 D (B 0x5b4f 42 (P 0x533e) (B 0x4c 60 (P 0x5d5a48) D))))),(P 0x605f57564f4c4846454443),(P 0x524f),(P 0x544f4d4c),(P 0x53504f4c4b),(B 0x8d594845 60 (P 0x564e4b) (B 0x9a6d5b4b 42 (P 0x4441) D)),(P 0x786c63625d59514f4a4541403f),(B 0x4846453c38 35 D (P 0x6761585756524c433a))]

theorem checkHp1_m21_26_86 : checkKAll (-21) (91) 26 86 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 86)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (peelOutside (91) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 86)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_86 = true := by rfl

def hp1Cert_m21_26_87 : List CertTree :=
[(P 0x8e8b57514b494845433f),(B 0x4c4b4942403f37 50 (P 0x5c514e4845) (B 0x45 72 (P 0x4643) (B 0x604e 42 (P 0x6c5f534d) (B 0 60 (B 0x6c5f48 51 (P 0x46) (P 0x51)) D)))),(P 0x4d4c4b4942403f),(P 0x6a675d5c584e4b49),(P 0x514f4e4c4b),(P 0x544d4c4b49),(P 0x5a58554e4b494542403f),(B 0x4b4942403e37 42 (P 0x5c524f44) (B 0 60 (B 0x5f48 51 (P 0x54524f4d) (P 0x6256)) D)),(B 0x4a41383130 32 D (B 0x4b434233 72 (P 0x3c) (B 0x5c54 80 D (B 0x34 42 (P 0x3e) (B 0 35 (B 0x3f3736 50 D (B 0x524e 51 (P 0x46) (B 0x51 60 (P 0x48) D))) (P 0x6b584e3f3736))))))]

theorem checkHp1_m21_26_87 : checkKAll (-21) (92) 26 87 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 87)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 87)) (peelOutside (92) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 87)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 87)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_87 = true := by rfl

def hp1Cert_m21_26_92 : List CertTree :=
[(B 0x615e524f4b484543403c3b36 80 D (P 0x3a)),(B 0x453b3632312d 32 D (B 0x4b2e 50 (P 0x5b5344a0915e54524f4037) (B 0x575237 42 (P 0x382f) (B 0 60 (P 0xa3a0978f5d5a483f) D)))),(B 0x6753524c4b4544 32 D (P 0x4946)),(P 0x4a49),(P 0x4f4c4b4946454443403d3c3b),(P 0x5653514c45443d),(B 0x50453d3b36322d 32 (P 0x6a584f4e4c44403c3a34312e) (B 0x946d61575334312e 60 (P 0x524c48) (P 0x8b825e))),(P 0x6d61524b4a484543403c3b36),(B 0x3b32 32 D (B 0x574b4233 86 D (B 0x2e 42 (P 0x38) (B 0 60 (B 0x5a5348 35 (P 0x3a36) (P 0x31)) D))))]

theorem checkHp1_m21_26_92 : checkKAll (-21) (97) 26 92 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 92)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (peelOutside (97) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 92)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_92 = true := by rfl

def hp1Cert_m21_26_95 : List CertTree :=
[(B 0x4b49484341342f 86 (P 0x5b58524d) (B 0x52 71 (P 0x4f) (B 0x9861 50 D (P 0x4f)))),(P 0x5d5c57524d49484745433d3c3a),(P 0x54525049484543),(P 0x616057524d4c4948453d3c3a),(P 0x53524b4948),(B 0x48443c3b362f2d 42 (P 0x38) (B 0x4d 60 (B 0x5a5350 32 (P 0x989169614b433d) (P 0x2e)) D))]

theorem checkHp1_m21_26_95 : checkKAll (-21) (100) 26 95 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 95)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (peelOutside (100) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 95)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_95 = true := by rfl

def t_m21_26_102_0 : CertTree := (B 0x665a574b4843423c363430 35 (P 0x514e453f3d31) (B 0x3f3a31 71 (B 0x4e 51 (P 0x68) (P 0x4f)) (P 0x61)))
theorem ct_m21_26_102_0 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 32 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) false t_m21_26_102_0 = true := by rfl
def t_m21_26_102_1 : CertTree := (B 0x302722 80 (B 0x57423e34332b 50 D (B 0x5236 42 (P 0x4438) (B 0xac47 86 (P 0x2e) (B 0x976d5c 51 (P 0x37) (B 0x51 60 (P 0x40) (B 0 65 D (B 0 87 D (B 0x985b 71 (P 0x3d28) (B 0 72 (B 0x3c 92 (X 0x28 LeafCert.inExtraK0) (X 0x28 LeafCert.inExtraK0)) (B 0x3c 92 (X 0x28 LeafCert.inExtraK0) (X 0x28 LeafCert.inExtraK0))))))))))) (B 0 87 (B 0x544b453624 50 (B 0x63 42 (P 0x5a4740382f) (B 0xac9d5a 60 (P 0x6d6c6965564a3f) (B 0x695e5d4e3f37 51 (P 0x33) (P 0x6148)))) (P 0x5a484342403f3d3a3734332d)) (B 0x24 50 (P 0x494846454342403f3d3c3a373634332d) (B 0x36 92 (B 0x69605754524b44423d3b34321f 51 (P 0x615651473c) (B 0x51 42 (P 0x3837) (B 0x37 60 (P 0x48) (B 0 86 D (B 0 65 (B 0x4f43 72 (X 0x4c3c LeafCert.inExtraK0) (X 0x4c3c LeafCert.inExtraK0)) (B 0x984f43 72 (X 0x3c LeafCert.inExtraK0) (X 0x3c LeafCert.inExtraK0))))))) (B 0x57281f 71 (B 0x4b4234 51 (P 0x5d4e4947453d3331) (P 0x4f3facaaa3a097686147)) (B 0x6952ac604b423d34 60 (B 0x5d483f 51 (P 0x61503c) (P 0x5150)) (B 0x85676149 51 (P 0x51503c) (B 0 42 (P 0xa653473e) (B 0x37 65 (B 0x432e 72 (X 0x4e453c LeafCert.inExtraK0) (X 0x554e3c LeafCert.inExtraK0)) (B 0x43 72 (B 0x4e3c 86 (X 0x632e LeafCert.inExtraK0) (X 0x552e LeafCert.inExtraK0)) (B 0x4e453c 86 (X 0x2e LeafCert.inExtraK0) (X 0x2e LeafCert.inExtraK0))))))))))))
theorem ct_m21_26_102_1 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 35 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) false t_m21_26_102_1 = true := by rfl
def t_m21_26_102_2 : CertTree := (P 0x4b483e3a333130)
theorem ct_m21_26_102_2 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 42 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) false t_m21_26_102_2 = true := by rfl
def t_m21_26_102_3 : CertTree := (B 0x4e4b49423f3d3a 60 (P 0x8180604840) (P 0x524840))
theorem ct_m21_26_102_3 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 50 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) false t_m21_26_102_3 = true := by rfl
def t_m21_26_102_4 : CertTree := (B 0x908e8b6857544e494136333130 42 (P 0x47453e3c) (P 0x504c47))
theorem ct_m21_26_102_4 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 51 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) false t_m21_26_102_4 = true := by rfl
def t_m21_26_102_5 : CertTree := (P 0x524b4a48454342403f3d)
theorem ct_m21_26_102_5 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 60 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) false t_m21_26_102_5 = true := by rfl
def t_m21_26_102_6 : CertTree := (P 0x554e4d4c484643423c)
theorem ct_m21_26_102_6 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 65 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_6 = true := by rfl
def t_m21_26_102_7 : CertTree := (B 0x55985754504e4b4947423d36 42 (P 0x443c) (P 0x4f))
theorem ct_m21_26_102_7 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 71 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_7 = true := by rfl
def t_m21_26_102_8 : CertTree := (B 0x7e6057544e494636 42 (P 0x55514f4745443c) (P 0x555251))
theorem ct_m21_26_102_8 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 72 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_8 = true := by rfl
def t_m21_26_102_9 : CertTree := (B 0x423f3e3a 72 (B 0x6249473c37 50 (P 0x523d36) (P 0x5d5436)) (P 0x806c6762543c))
theorem ct_m21_26_102_9 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 80 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_9 = true := by rfl
def t_m21_26_102_10 : CertTree := (B 0x5a49454342413f3a333130 51 (P 0x473c) (P 0x4b37))
theorem ct_m21_26_102_10 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 86 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_10 = true := by rfl
def t_m21_26_102_11 : CertTree := (B 0x313028 51 (P 0x6966574133) (B 0x57 80 (P 0x6c624b483e3d2b) (B 0 65 (P 0x4d4c4b4843423a) (B 0 50 (B 0x634b453d2d 60 (P 0x4c499d69564a483f) (P 0x584e4948403f37)) (B 0x6a5b5a4c4b48403d362e2d 60 (P 0x4a3f37) (P 0x6d5e5d4f4e3f37))))))
theorem ct_m21_26_102_11 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 87 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_11 = true := by rfl
def t_m21_26_102_12 : CertTree := (B 0xb53d3b3231302721 51 (P 0x8c7e6d5756999068666147) (P 0x695f4942aa9e926157))
theorem ct_m21_26_102_12 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 92 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_12 = true := by rfl
def t_m21_26_102_13 : CertTree := (P 0x6253524b484342)
theorem ct_m21_26_102_13 : checkOneKTree (-21) (107) 26 102 0x4090c10182100c840904000000 0x40000000000000000004000000 0x20190c125860a4c908960224804 95 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) true t_m21_26_102_13 = true := by rfl
def hp1Cert_m21_26_102 : List CertTree := [t_m21_26_102_0,t_m21_26_102_1,t_m21_26_102_2,t_m21_26_102_3,t_m21_26_102_4,t_m21_26_102_5,t_m21_26_102_6,t_m21_26_102_7,t_m21_26_102_8,t_m21_26_102_9,t_m21_26_102_10,t_m21_26_102_11,t_m21_26_102_12,t_m21_26_102_13]

theorem checkHp1_m21_26_102 : checkKAll (-21) (107) 26 102 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 102)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_102 = true := by
  have hPc : (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 102)) = 0x4090c10182100c840904000000 := by rfl
  have hPr : (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) = 0x40000000000000000004000000 := by rfl
  have hRem : (peelOutside (107) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 102)) (-21))))) = 0x20190c125860a4c908960224804 := by rfl
  rw [hRem, hPc, hPr]; unfold hp1Cert_m21_26_102
  refine checkKAll_of_dirs (cs1 := [t_m21_26_102_6,t_m21_26_102_7,t_m21_26_102_8,t_m21_26_102_9,t_m21_26_102_10,t_m21_26_102_11,t_m21_26_102_12,t_m21_26_102_13]) (aBits := [32,35,42,47,50,51,60]) (bBits := [65,71,72,80,86,87,92,95]) rfl rfl rfl ?_ ?_
  · refine checkKDirList_cons_tree ct_m21_26_102_0 ?_; refine checkKDirList_cons_tree ct_m21_26_102_1 ?_; refine checkKDirList_cons_tree ct_m21_26_102_2 ?_; refine checkKDirList_cons_skip_dead rfl ?_; refine checkKDirList_cons_tree ct_m21_26_102_3 ?_; refine checkKDirList_cons_tree ct_m21_26_102_4 ?_; refine checkKDirList_cons_tree ct_m21_26_102_5 ?_; rfl
  · refine checkKDirList_cons_tree ct_m21_26_102_6 ?_; refine checkKDirList_cons_tree ct_m21_26_102_7 ?_; refine checkKDirList_cons_tree ct_m21_26_102_8 ?_; refine checkKDirList_cons_tree ct_m21_26_102_9 ?_; refine checkKDirList_cons_tree ct_m21_26_102_10 ?_; refine checkKDirList_cons_tree ct_m21_26_102_11 ?_; refine checkKDirList_cons_tree ct_m21_26_102_12 ?_; refine checkKDirList_cons_tree ct_m21_26_102_13 ?_; rfl

def hp1Cert_m21_26_107 : List CertTree :=
[(B 0x524b44433c 35 (P 0x46) (B 0x3a 87 (P 0x6e5145) (B 0x45 42 (P 0x4d41) (B 0 60 (P 0x5f53) D)))),(B 0x4b403635312c2723221e 87 (P 0x4224) (B 0x452d 72 (P 0x5144433c33) (B 0x3c 42 (P 0x3e20) (B 0x44 60 (P 0x594332) D)))),(P 0x4b474443),(P 0x4f4b4544433d3c),(P 0x4b4544),(B 0x6d524b4544403c3635312e2d2c 60 (P 0x32) D),(P 0x47),(B 0x61524b4443403c363534312d2c2723 80 (P 0x6d584f473d2e2b) (P 0xafa06d5e564f4c2b)),(B 0x443c3635312d2c2723221e 71 (P 0x4f4b49474643281f) (B 0x6143 60 (P 0x9653504b32) (B 0x534b 42 (P 0x413e20) D))),(B 0x35312c232221 51 (P 0x4a4429) (P 0x56504b96958366))]

theorem checkHp1_m21_26_107 : checkKAll (-21) (112) 26 107 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 107)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (peelOutside (112) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 107)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_107 = true := by rfl

def hp1Cert_m21_26_116 : List CertTree :=
[(B 0x4b48433c2e2d2c 50 (B 0x9861 42 (P 0x41) (B 0 51 (P 0x4a) (B 0 60 (P 0x53) (B 0 102 (P 0x3f) D)))) (B 0 92 (B 0x8d61 86 (P 0x49) (P 0x52)) (B 0 86 (B 0x52383431 35 (P 0x403d3a) (P 0x403d3a)) (B 0 80 (P 0x4c97966d3834) (B 0 42 (B 0xa98b624d443832 71 (P 0x5f40) (P 0x61)) (B 0x38 65 (P 0xa36aa99b67524c49) (B 0x67 107 (P 0x9155524f) (B 0x4c49 35 D (P 0x614f4d3d3a3731))))))))),(B 0x2c2723221a191613 92 (P 0x5e9a9861573b363028) (B 0x383128 42 (P 0x4443403e17) (B 0x3e 51 (P 0x4d434020) (B 0x4d473b 72 (P 0x60434035) (B 0xa75c 102 (P 0x6a63605d5a544540333015) (B 0x15 60 (P 0x56434029) D)))))),(P 0x92806252a0995748433e3c383634322e2d282725),(B 0x3b382c2b 60 (P 0x4332) D),(P 0x5756524d4843413e3c3b36342e2d),(B 0x47453b38362e2d2c27 60 (P 0x4335343229) D),(B 0x514d3b3830 60 (P 0x32) D),(B 0x3b382c2b 60 (P 0x4332) D),(B 0x2c2322211a16 42 (P 0x4b4743423e3c3b38372017) (B 0x38 51 (P 0x413e3c3b37292520) (B 0x3b 60 (P 0x4a43423e3c373229) (B 0x42aa53 87 (P 0x4d45433e3d372d) (B 0x4d 71 (P 0x4b3f3628) (B 0 35 (B 0x9d5a473d31302e27 50 D (B 0x3f 92 D (B 0 65 (B 0x37 80 D (B 0 72 (X 0x3c LeafCert.inExtraK0) (X 0x3c LeafCert.inExtraK0))) (B 0x37 72 (B 0x3c 80 (X 0x34 LeafCert.inExtraK0) (X 0x34 LeafCert.inExtraK0)) (B 0x3c 80 (X 0x34 LeafCert.inExtraK0) (X 0x34 LeafCert.inExtraK0)))))) (B 0x694e473f3d313027 72 (P 0x3c) (P 0x5c3e)))))))),(B 0x382c2723221e1a191613 42 (P 0x4443403e17) (B 0xb0a19a6625 50 (P 0x88613b3428) (B 0x4540363128 51 (P 0x4620) (B 0x3b 71 (P 0x615e4f34) (P 0x614f34)))))]

theorem checkHp1_m21_26_116 : checkKAll (-21) (121) 26 116 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 116)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (peelOutside (121) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 116)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_116 = true := by rfl

def hp1Cert_m21_26_117 : List CertTree :=
[(B 0x665748433c34332e2d 102 (P 0x4542) (B 0x42 35 (P 0x403f) (B 0x3630 87 (P 0x453f) (B 0x51 51 (P 0x6856504b) (B 0 65 (P 0x4e) (B 0 71 (P 0x5a4b453f) (B 0 42 (B 0x37 50 (P 0x47453f) (P 0x47453f)) (P 0x614b37)))))))),(P 0x5754514e48433f3d3c37363433302e2d),(P 0x4b47433c3a),(B 0x483f3d363130 72 (P 0x4342) (P 0x4543)),(P 0x4746403f3d363130),(P 0x6d605f59584846443f3d),(P 0x514846413f3d3c36),(P 0x8e6963555448403f3d36),(P 0x544f4c4846403f3d363130),(P 0x6c62534d434138363130),(B 0x4831302827 95 (P 0x6c625a534b4341382b) (B 0x5a2b 50 (P 0x433f3d3c3a3634332d) (B 0x3f 80 (P 0x806c624b47423d3c3a) (B 0x4b 87 (P 0x7c6c4c403633) (B 0x33 92 (P 0x654c45a1a061) (B 0xa7453d 42 (P 0x373225) (B 0x6e4c 51 (P 0x4746402e) (B 0xa14f2e 65 D (P 0x5b))))))))),(B 0x44353431302c272221 51 (P 0x4a433c38) (P 0x51aaa19a9266)),(B 0x3b2b 35 (P 0x4b3f3e38) (B 0x30 107 (P 0x403f3e38) (B 0x31 51 (P 0x5041) (B 0 60 (P 0x6e67594a) (B 0 80 (P 0x806d6c584b3e34) (B 0 86 (P 0x4b3f3e38) (B 0 87 (P 0x4b3f3e38) (B 0 92 (P 0x5a585047) (B 0 32 (B 0x9252514d49433c34332e2d 72 (P 0x60) (P 0x56)) (B 0x914d4b433e3d3c34332e2d 42 (P 0x4737) (P 0x5a37)))))))))))]

theorem checkHp1_m21_26_117 : checkKAll (-21) (122) 26 117 (Nat.land 0x30084090c10182100c840904000000 (rangeMask 26 117)) (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 117)) (peelOutside (122) 40 (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 117)) (shiftMask (Nat.lor (Nat.shiftLeft 1 26) (Nat.shiftLeft 1 117)) (-21))))) (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) hp1Cert_m21_26_117 = true := by rfl

def hp0Cert_m21_26 : List (List CertTree) := [hp1Cert_m21_26_42,hp1Cert_m21_26_50,hp1Cert_m21_26_51,hp1Cert_m21_26_60,hp1Cert_m21_26_65,hp1Cert_m21_26_71,hp1Cert_m21_26_72,hp1Cert_m21_26_80,hp1Cert_m21_26_86,hp1Cert_m21_26_87,hp1Cert_m21_26_92,hp1Cert_m21_26_95,hp1Cert_m21_26_102,hp1Cert_m21_26_107,hp1Cert_m21_26_116,hp1Cert_m21_26_117]

theorem checkHp0_m21_26 : checkHp0Cert (-21) 0x30084090c10182100c840904000000 26 (inExtraK0 (-21)) (inExtra (-21)) (inLoss (-21)) [32,35,42,47,50,51,60,65,71,72,80,86,87,92,95,102,107,116,117] hp0Cert_m21_26 = true := by
  unfold hp0Cert_m21_26
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_skip_A rfl rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_42 ?_
  refine checkHp0Cert_skip_shift rfl ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_50 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_51 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_60 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_65 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_71 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_72 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_80 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_86 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_87 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_92 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_95 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_102 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_107 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_116 ?_
  refine checkHp0Cert_cons rfl rfl rfl checkHp1_m21_26_117 ?_
  rfl

end Gk04
