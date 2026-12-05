import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part14
private theorem t169_170 : checkRun wideCheck 1 169=true := by decide +kernel
private theorem t170_171 : checkRun wideCheck 1 170=true := by decide +kernel
private theorem t171_172 : checkRun wideCheck 1 171=true := by decide +kernel
private theorem t170_172 : checkRun wideCheck 2 170=true := checkRun_join (p:=wideCheck) (s:=170) (n:=1) (m:=1) t170_171 t171_172
private theorem t169_172 : checkRun wideCheck 3 169=true := checkRun_join (p:=wideCheck) (s:=169) (n:=1) (m:=2) t169_170 t170_172
private theorem t172_173 : checkRun wideCheck 1 172=true := by decide +kernel
private theorem t173_174 : checkRun wideCheck 1 173=true := by decide +kernel
private theorem t174_175 : checkRun wideCheck 1 174=true := by decide +kernel
private theorem t173_175 : checkRun wideCheck 2 173=true := checkRun_join (p:=wideCheck) (s:=173) (n:=1) (m:=1) t173_174 t174_175
private theorem t172_175 : checkRun wideCheck 3 172=true := checkRun_join (p:=wideCheck) (s:=172) (n:=1) (m:=2) t172_173 t173_175
private theorem t169_175 : checkRun wideCheck 6 169=true := checkRun_join (p:=wideCheck) (s:=169) (n:=3) (m:=3) t169_172 t172_175
private theorem t175_176 : checkRun wideCheck 1 175=true := by decide +kernel
private theorem t176_177 : checkRun wideCheck 1 176=true := by decide +kernel
private theorem t177_178 : checkRun wideCheck 1 177=true := by decide +kernel
private theorem t176_178 : checkRun wideCheck 2 176=true := checkRun_join (p:=wideCheck) (s:=176) (n:=1) (m:=1) t176_177 t177_178
private theorem t175_178 : checkRun wideCheck 3 175=true := checkRun_join (p:=wideCheck) (s:=175) (n:=1) (m:=2) t175_176 t176_178
private theorem t178_179 : checkRun wideCheck 1 178=true := by decide +kernel
private theorem t179_180 : checkRun wideCheck 1 179=true := by decide +kernel
private theorem t180_181 : checkRun wideCheck 1 180=true := by decide +kernel
private theorem t179_181 : checkRun wideCheck 2 179=true := checkRun_join (p:=wideCheck) (s:=179) (n:=1) (m:=1) t179_180 t180_181
private theorem t178_181 : checkRun wideCheck 3 178=true := checkRun_join (p:=wideCheck) (s:=178) (n:=1) (m:=2) t178_179 t179_181
private theorem t175_181 : checkRun wideCheck 6 175=true := checkRun_join (p:=wideCheck) (s:=175) (n:=3) (m:=3) t175_178 t178_181
private theorem t169_181 : checkRun wideCheck 12 169=true := checkRun_join (p:=wideCheck) (s:=169) (n:=6) (m:=6) t169_175 t175_181
alias bound := t169_181
end ButheAnchor.Seven.Extended.Prime40Part14
