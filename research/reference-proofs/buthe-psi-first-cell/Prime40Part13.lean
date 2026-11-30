import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part13
private theorem t157_158 : checkRun wideCheck 1 157=true := by decide +kernel
private theorem t158_159 : checkRun wideCheck 1 158=true := by decide +kernel
private theorem t159_160 : checkRun wideCheck 1 159=true := by decide +kernel
private theorem t158_160 : checkRun wideCheck 2 158=true := checkRun_join (p:=wideCheck) (s:=158) (n:=1) (m:=1) t158_159 t159_160
private theorem t157_160 : checkRun wideCheck 3 157=true := checkRun_join (p:=wideCheck) (s:=157) (n:=1) (m:=2) t157_158 t158_160
private theorem t160_161 : checkRun wideCheck 1 160=true := by decide +kernel
private theorem t161_162 : checkRun wideCheck 1 161=true := by decide +kernel
private theorem t162_163 : checkRun wideCheck 1 162=true := by decide +kernel
private theorem t161_163 : checkRun wideCheck 2 161=true := checkRun_join (p:=wideCheck) (s:=161) (n:=1) (m:=1) t161_162 t162_163
private theorem t160_163 : checkRun wideCheck 3 160=true := checkRun_join (p:=wideCheck) (s:=160) (n:=1) (m:=2) t160_161 t161_163
private theorem t157_163 : checkRun wideCheck 6 157=true := checkRun_join (p:=wideCheck) (s:=157) (n:=3) (m:=3) t157_160 t160_163
private theorem t163_164 : checkRun wideCheck 1 163=true := by decide +kernel
private theorem t164_165 : checkRun wideCheck 1 164=true := by decide +kernel
private theorem t165_166 : checkRun wideCheck 1 165=true := by decide +kernel
private theorem t164_166 : checkRun wideCheck 2 164=true := checkRun_join (p:=wideCheck) (s:=164) (n:=1) (m:=1) t164_165 t165_166
private theorem t163_166 : checkRun wideCheck 3 163=true := checkRun_join (p:=wideCheck) (s:=163) (n:=1) (m:=2) t163_164 t164_166
private theorem t166_167 : checkRun wideCheck 1 166=true := by decide +kernel
private theorem t167_168 : checkRun wideCheck 1 167=true := by decide +kernel
private theorem t168_169 : checkRun wideCheck 1 168=true := by decide +kernel
private theorem t167_169 : checkRun wideCheck 2 167=true := checkRun_join (p:=wideCheck) (s:=167) (n:=1) (m:=1) t167_168 t168_169
private theorem t166_169 : checkRun wideCheck 3 166=true := checkRun_join (p:=wideCheck) (s:=166) (n:=1) (m:=2) t166_167 t167_169
private theorem t163_169 : checkRun wideCheck 6 163=true := checkRun_join (p:=wideCheck) (s:=163) (n:=3) (m:=3) t163_166 t166_169
private theorem t157_169 : checkRun wideCheck 12 157=true := checkRun_join (p:=wideCheck) (s:=157) (n:=6) (m:=6) t157_163 t163_169
alias bound := t157_169
end ButheAnchor.Seven.Extended.Prime40Part13
