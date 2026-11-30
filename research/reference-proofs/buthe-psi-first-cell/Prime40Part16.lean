import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part16
private theorem t193_194 : checkRun wideCheck 1 193=true := by decide +kernel
private theorem t194_195 : checkRun wideCheck 1 194=true := by decide +kernel
private theorem t195_196 : checkRun wideCheck 1 195=true := by decide +kernel
private theorem t194_196 : checkRun wideCheck 2 194=true := checkRun_join (p:=wideCheck) (s:=194) (n:=1) (m:=1) t194_195 t195_196
private theorem t193_196 : checkRun wideCheck 3 193=true := checkRun_join (p:=wideCheck) (s:=193) (n:=1) (m:=2) t193_194 t194_196
private theorem t196_197 : checkRun wideCheck 1 196=true := by decide +kernel
private theorem t197_198 : checkRun wideCheck 1 197=true := by decide +kernel
private theorem t198_199 : checkRun wideCheck 1 198=true := by decide +kernel
private theorem t197_199 : checkRun wideCheck 2 197=true := checkRun_join (p:=wideCheck) (s:=197) (n:=1) (m:=1) t197_198 t198_199
private theorem t196_199 : checkRun wideCheck 3 196=true := checkRun_join (p:=wideCheck) (s:=196) (n:=1) (m:=2) t196_197 t197_199
private theorem t193_199 : checkRun wideCheck 6 193=true := checkRun_join (p:=wideCheck) (s:=193) (n:=3) (m:=3) t193_196 t196_199
private theorem t199_200 : checkRun wideCheck 1 199=true := by decide +kernel
private theorem t200_201 : checkRun wideCheck 1 200=true := by decide +kernel
private theorem t201_202 : checkRun wideCheck 1 201=true := by decide +kernel
private theorem t200_202 : checkRun wideCheck 2 200=true := checkRun_join (p:=wideCheck) (s:=200) (n:=1) (m:=1) t200_201 t201_202
private theorem t199_202 : checkRun wideCheck 3 199=true := checkRun_join (p:=wideCheck) (s:=199) (n:=1) (m:=2) t199_200 t200_202
private theorem t202_203 : checkRun wideCheck 1 202=true := by decide +kernel
private theorem t203_204 : checkRun wideCheck 1 203=true := by decide +kernel
private theorem t204_205 : checkRun wideCheck 1 204=true := by decide +kernel
private theorem t203_205 : checkRun wideCheck 2 203=true := checkRun_join (p:=wideCheck) (s:=203) (n:=1) (m:=1) t203_204 t204_205
private theorem t202_205 : checkRun wideCheck 3 202=true := checkRun_join (p:=wideCheck) (s:=202) (n:=1) (m:=2) t202_203 t203_205
private theorem t199_205 : checkRun wideCheck 6 199=true := checkRun_join (p:=wideCheck) (s:=199) (n:=3) (m:=3) t199_202 t202_205
private theorem t193_205 : checkRun wideCheck 12 193=true := checkRun_join (p:=wideCheck) (s:=193) (n:=6) (m:=6) t193_199 t199_205
alias bound := t193_205
end ButheAnchor.Seven.Extended.Prime40Part16
