module

public import EHP.Certificates.Generated.Trig.Chunk01

@[expose] public section

open Inclusion

namespace EHP.TrigTable

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def entry032 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 441203958630471785 60) (Dyadic.ofIntWithPrec 441203958630471906 60)), (.Icc (Dyadic.ofIntWithPrec 1065160580698383061 60) (Dyadic.ofIntWithPrec 1065160580698383180 60)))

theorem step032 : trigWitnessStepCheck entry031 entry032 = true := by
  decide +kernel

theorem valid032 : TrigWitnessValid 32 entry032 :=
  trigWitness_step 31 entry031 entry032 valid031 step032

def entry033 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 454241895630304637 60) (Dyadic.ofIntWithPrec 454241895630304763 60)), (.Icc (Dyadic.ofIntWithPrec 1059666124795495712 60) (Dyadic.ofIntWithPrec 1059666124795495836 60)))

theorem step033 : trigWitnessStepCheck entry032 entry033 = true := by
  decide +kernel

theorem valid033 : TrigWitnessValid 33 entry033 :=
  trigWitness_step 32 entry032 entry033 valid032 step033

def entry034 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 467211425471488570 60) (Dyadic.ofIntWithPrec 467211425471488701 60)), (.Icc (Dyadic.ofIntWithPrec 1054012087071972499 60) (Dyadic.ofIntWithPrec 1054012087071972628 60)))

theorem step034 : trigWitnessStepCheck entry033 entry034 = true := by
  decide +kernel

theorem valid034 : TrigWitnessValid 34 entry034 :=
  trigWitness_step 33 entry033 entry034 valid033 step034

def entry035 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 480110594990535183 60) (Dyadic.ofIntWithPrec 480110594990535318 60)), (.Icc (Dyadic.ofIntWithPrec 1048199319005097398 60) (Dyadic.ofIntWithPrec 1048199319005097532 60)))

theorem step035 : trigWitnessStepCheck entry034 entry035 = true := by
  decide +kernel

theorem valid035 : TrigWitnessValid 35 entry035 :=
  trigWitness_step 34 entry034 entry035 valid034 step035

def entry036 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 492937461619961781 60) (Dyadic.ofIntWithPrec 492937461619961920 60)), (.Icc (Dyadic.ofIntWithPrec 1042228695976360240 60) (Dyadic.ofIntWithPrec 1042228695976360379 60)))

theorem step036 : trigWitnessStepCheck entry035 entry036 = true := by
  decide +kernel

theorem valid036 : TrigWitnessValid 36 entry036 :=
  trigWitness_step 35 entry035 entry036 valid035 step036

def entry037 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 505690093680834896 60) (Dyadic.ofIntWithPrec 505690093680835039 60)), (.Icc (Dyadic.ofIntWithPrec 1036101117139627476 60) (Dyadic.ofIntWithPrec 1036101117139627619 60)))

theorem step037 : trigWitnessStepCheck entry036 entry037 = true := by
  decide +kernel

theorem valid037 : TrigWitnessValid 37 entry037 :=
  trigWitness_step 36 entry036 entry037 valid036 step037

def entry038 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 518366570673674027 60) (Dyadic.ofIntWithPrec 518366570673674175 60)), (.Icc (Dyadic.ofIntWithPrec 1029817505285732910 60) (Dyadic.ofIntWithPrec 1029817505285733058 60)))

theorem step038 : trigWitnessStepCheck entry037 entry038 = true := by
  decide +kernel

theorem valid038 : TrigWitnessValid 38 entry038 :=
  trigWitness_step 37 entry037 entry038 valid037 step038

def entry039 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 530964983567671800 60) (Dyadic.ofIntWithPrec 530964983567671953 60)), (.Icc (Dyadic.ofIntWithPrec 1023378806703508799 60) (Dyadic.ofIntWithPrec 1023378806703508952 60)))

theorem step039 : trigWitnessStepCheck entry038 entry039 = true := by
  decide +kernel

theorem valid039 : TrigWitnessValid 39 entry039 :=
  trigWitness_step 38 entry038 entry039 valid038 step039

def entry040 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 543483435088186983 60) (Dyadic.ofIntWithPrec 543483435088187142 60)), (.Icc (Dyadic.ofIntWithPrec 1016785991037278231 60) (Dyadic.ofIntWithPrec 1016785991037278389 60)))

theorem step040 : trigWitnessStepCheck entry039 entry040 = true := by
  decide +kernel

theorem valid040 : TrigWitnessValid 40 entry040 :=
  trigWitness_step 39 entry039 entry040 valid039 step040

def entry041 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 555920040002467070 60) (Dyadic.ofIntWithPrec 555920040002467235 60)), (.Icc (Dyadic.ofIntWithPrec 1010040051140830259 60) (Dyadic.ofIntWithPrec 1010040051140830421 60)))

theorem step041 : trigWitnessStepCheck entry040 entry041 = true := by
  decide +kernel

theorem valid041 : TrigWitnessValid 41 entry041 :=
  trigWitness_step 40 entry040 entry041 valid040 step041

def entry042 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 568272925403557399 60) (Dyadic.ofIntWithPrec 568272925403557570 60)), (.Icc (Dyadic.ofIntWithPrec 1003142002927899770 60) (Dyadic.ofIntWithPrec 1003142002927899936 60)))

theorem step042 : trigWitnessStepCheck entry041 entry042 = true := by
  decide +kernel

theorem valid042 : TrigWitnessValid 42 entry042 :=
  trigWitness_step 41 entry041 entry042 valid041 step042

def entry043 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 580540230992354050 60) (Dyadic.ofIntWithPrec 580540230992354226 60)), (.Icc (Dyadic.ofIntWithPrec 996092885219174615 60) (Dyadic.ofIntWithPrec 996092885219174787 60)))

theorem step043 : trigWitnessStepCheck entry042 entry043 = true := by
  decide +kernel

theorem valid043 : TrigWitnessValid 43 entry043 :=
  trigWitness_step 42 entry042 entry043 valid042 step043

def entry044 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 592720109357758045 60) (Dyadic.ofIntWithPrec 592720109357758227 60)), (.Icc (Dyadic.ofIntWithPrec 988893759585853037 60) (Dyadic.ofIntWithPrec 988893759585853215 60)))

theorem step044 : trigWitnessStepCheck entry043 entry044 = true := by
  decide +kernel

theorem valid044 : TrigWitnessValid 44 entry044 :=
  trigWitness_step 43 entry043 entry044 valid043 step044

def entry045 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 604810726254888669 60) (Dyadic.ofIntWithPrec 604810726254888857 60)), (.Icc (Dyadic.ofIntWithPrec 981545710189774949 60) (Dyadic.ofIntWithPrec 981545710189775132 60)))

theorem step045 : trigWitnessStepCheck entry044 entry045 = true := by
  decide +kernel

theorem valid045 : TrigWitnessValid 45 entry045 :=
  trigWitness_step 44 entry044 entry045 valid044 step045

def entry046 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 616810260881313997 60) (Dyadic.ofIntWithPrec 616810260881314191 60)), (.Icc (Dyadic.ofIntWithPrec 974049843620151149 60) (Dyadic.ofIntWithPrec 974049843620151338 60)))

theorem step046 : trigWitnessStepCheck entry045 entry046 = true := by
  decide +kernel

theorem valid046 : TrigWitnessValid 46 entry046 :=
  trigWitness_step 45 entry045 entry046 valid045 step046

def entry047 : Interval Dyadic × Interval Dyadic :=
  ((.Icc (Dyadic.ofIntWithPrec 628716906151257048 60) (Dyadic.ofIntWithPrec 628716906151257248 60)), (.Icc (Dyadic.ofIntWithPrec 966407288726915060 60) (Dyadic.ofIntWithPrec 966407288726915255 60)))

theorem step047 : trigWitnessStepCheck entry046 entry047 = true := by
  decide +kernel

theorem valid047 : TrigWitnessValid 47 entry047 :=
  trigWitness_step 46 entry046 entry047 valid046 step047

end EHP.TrigTable
