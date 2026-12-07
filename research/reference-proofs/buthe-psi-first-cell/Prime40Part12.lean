import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part12
private theorem t145_146 : checkRun wideCheck 1 145=true := by decide +kernel
private theorem t146_147 : checkRun wideCheck 1 146=true := by decide +kernel
private theorem t147_148 : checkRun wideCheck 1 147=true := by decide +kernel
private theorem t146_148 : checkRun wideCheck 2 146=true := checkRun_join (p:=wideCheck) (s:=146) (n:=1) (m:=1) t146_147 t147_148
private theorem t145_148 : checkRun wideCheck 3 145=true := checkRun_join (p:=wideCheck) (s:=145) (n:=1) (m:=2) t145_146 t146_148
private theorem t148_149 : checkRun wideCheck 1 148=true := by decide +kernel
private theorem t149_150 : checkRun wideCheck 1 149=true := by decide +kernel
private theorem t150_151 : checkRun wideCheck 1 150=true := by decide +kernel
private theorem t149_151 : checkRun wideCheck 2 149=true := checkRun_join (p:=wideCheck) (s:=149) (n:=1) (m:=1) t149_150 t150_151
private theorem t148_151 : checkRun wideCheck 3 148=true := checkRun_join (p:=wideCheck) (s:=148) (n:=1) (m:=2) t148_149 t149_151
private theorem t145_151 : checkRun wideCheck 6 145=true := checkRun_join (p:=wideCheck) (s:=145) (n:=3) (m:=3) t145_148 t148_151
private theorem t151_152 : checkRun wideCheck 1 151=true := by decide +kernel
private theorem t152_153 : checkRun wideCheck 1 152=true := by decide +kernel
private theorem t153_154 : checkRun wideCheck 1 153=true := by decide +kernel
private theorem t152_154 : checkRun wideCheck 2 152=true := checkRun_join (p:=wideCheck) (s:=152) (n:=1) (m:=1) t152_153 t153_154
private theorem t151_154 : checkRun wideCheck 3 151=true := checkRun_join (p:=wideCheck) (s:=151) (n:=1) (m:=2) t151_152 t152_154
private theorem t154_155 : checkRun wideCheck 1 154=true := by decide +kernel
private theorem t155_156 : checkRun wideCheck 1 155=true := by decide +kernel
private theorem t156_157 : checkRun wideCheck 1 156=true := by decide +kernel
private theorem t155_157 : checkRun wideCheck 2 155=true := checkRun_join (p:=wideCheck) (s:=155) (n:=1) (m:=1) t155_156 t156_157
private theorem t154_157 : checkRun wideCheck 3 154=true := checkRun_join (p:=wideCheck) (s:=154) (n:=1) (m:=2) t154_155 t155_157
private theorem t151_157 : checkRun wideCheck 6 151=true := checkRun_join (p:=wideCheck) (s:=151) (n:=3) (m:=3) t151_154 t154_157
private theorem t145_157 : checkRun wideCheck 12 145=true := checkRun_join (p:=wideCheck) (s:=145) (n:=6) (m:=6) t145_151 t151_157
alias bound := t145_157
end ButheAnchor.Seven.Extended.Prime40Part12
