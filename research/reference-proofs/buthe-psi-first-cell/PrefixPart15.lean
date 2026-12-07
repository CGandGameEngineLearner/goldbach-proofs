import PrefixData
namespace ButheAnchor.Seven.PrefixPart15
private theorem k0_1 : checkRun (blockTest smallWord) 4 3840=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 3844=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 3840=true := checkRun_join (p:=blockTest smallWord) (s:=3840) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 3848=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 3852=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 3848=true := checkRun_join (p:=blockTest smallWord) (s:=3848) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 3840=true := checkRun_join (p:=blockTest smallWord) (s:=3840) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 3856=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 3860=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 3856=true := checkRun_join (p:=blockTest smallWord) (s:=3856) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 3864=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 3868=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 3864=true := checkRun_join (p:=blockTest smallWord) (s:=3864) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 3856=true := checkRun_join (p:=blockTest smallWord) (s:=3856) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 3840=true := checkRun_join (p:=blockTest smallWord) (s:=3840) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 3872=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 3876=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 3872=true := checkRun_join (p:=blockTest smallWord) (s:=3872) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 3880=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 3884=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 3880=true := checkRun_join (p:=blockTest smallWord) (s:=3880) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 3872=true := checkRun_join (p:=blockTest smallWord) (s:=3872) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 3888=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 3892=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 3888=true := checkRun_join (p:=blockTest smallWord) (s:=3888) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 3896=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 3900=true := by decide +kernel
private theorem k16_17 : checkRun (blockTest smallWord) 3 3904=true := by decide +kernel
private theorem k15_17 : checkRun (blockTest smallWord) 7 3900=true := checkRun_join (p:=blockTest smallWord) (s:=3900) (n:=4) (m:=3) k15_16 k16_17
private theorem k14_17 : checkRun (blockTest smallWord) 11 3896=true := checkRun_join (p:=blockTest smallWord) (s:=3896) (n:=4) (m:=7) k14_15 k15_17
private theorem k12_17 : checkRun (blockTest smallWord) 19 3888=true := checkRun_join (p:=blockTest smallWord) (s:=3888) (n:=8) (m:=11) k12_14 k14_17
private theorem k8_17 : checkRun (blockTest smallWord) 35 3872=true := checkRun_join (p:=blockTest smallWord) (s:=3872) (n:=16) (m:=19) k8_12 k12_17
private theorem k0_17 : checkRun (blockTest smallWord) 67 3840=true := checkRun_join (p:=blockTest smallWord) (s:=3840) (n:=32) (m:=35) k0_8 k8_17
alias bound := k0_17
end ButheAnchor.Seven.PrefixPart15
