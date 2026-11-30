import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part11
private theorem t133_134 : checkRun wideCheck 1 133=true := by decide +kernel
private theorem t134_135 : checkRun wideCheck 1 134=true := by decide +kernel
private theorem t135_136 : checkRun wideCheck 1 135=true := by decide +kernel
private theorem t134_136 : checkRun wideCheck 2 134=true := checkRun_join (p:=wideCheck) (s:=134) (n:=1) (m:=1) t134_135 t135_136
private theorem t133_136 : checkRun wideCheck 3 133=true := checkRun_join (p:=wideCheck) (s:=133) (n:=1) (m:=2) t133_134 t134_136
private theorem t136_137 : checkRun wideCheck 1 136=true := by decide +kernel
private theorem t137_138 : checkRun wideCheck 1 137=true := by decide +kernel
private theorem t138_139 : checkRun wideCheck 1 138=true := by decide +kernel
private theorem t137_139 : checkRun wideCheck 2 137=true := checkRun_join (p:=wideCheck) (s:=137) (n:=1) (m:=1) t137_138 t138_139
private theorem t136_139 : checkRun wideCheck 3 136=true := checkRun_join (p:=wideCheck) (s:=136) (n:=1) (m:=2) t136_137 t137_139
private theorem t133_139 : checkRun wideCheck 6 133=true := checkRun_join (p:=wideCheck) (s:=133) (n:=3) (m:=3) t133_136 t136_139
private theorem t139_140 : checkRun wideCheck 1 139=true := by decide +kernel
private theorem t140_141 : checkRun wideCheck 1 140=true := by decide +kernel
private theorem t141_142 : checkRun wideCheck 1 141=true := by decide +kernel
private theorem t140_142 : checkRun wideCheck 2 140=true := checkRun_join (p:=wideCheck) (s:=140) (n:=1) (m:=1) t140_141 t141_142
private theorem t139_142 : checkRun wideCheck 3 139=true := checkRun_join (p:=wideCheck) (s:=139) (n:=1) (m:=2) t139_140 t140_142
private theorem t142_143 : checkRun wideCheck 1 142=true := by decide +kernel
private theorem t143_144 : checkRun wideCheck 1 143=true := by decide +kernel
private theorem t144_145 : checkRun wideCheck 1 144=true := by decide +kernel
private theorem t143_145 : checkRun wideCheck 2 143=true := checkRun_join (p:=wideCheck) (s:=143) (n:=1) (m:=1) t143_144 t144_145
private theorem t142_145 : checkRun wideCheck 3 142=true := checkRun_join (p:=wideCheck) (s:=142) (n:=1) (m:=2) t142_143 t143_145
private theorem t139_145 : checkRun wideCheck 6 139=true := checkRun_join (p:=wideCheck) (s:=139) (n:=3) (m:=3) t139_142 t142_145
private theorem t133_145 : checkRun wideCheck 12 133=true := checkRun_join (p:=wideCheck) (s:=133) (n:=6) (m:=6) t133_139 t139_145
alias bound := t133_145
end ButheAnchor.Seven.Extended.Prime40Part11
