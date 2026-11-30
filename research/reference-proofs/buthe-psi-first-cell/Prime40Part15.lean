import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part15
private theorem t181_182 : checkRun wideCheck 1 181=true := by decide +kernel
private theorem t182_183 : checkRun wideCheck 1 182=true := by decide +kernel
private theorem t183_184 : checkRun wideCheck 1 183=true := by decide +kernel
private theorem t182_184 : checkRun wideCheck 2 182=true := checkRun_join (p:=wideCheck) (s:=182) (n:=1) (m:=1) t182_183 t183_184
private theorem t181_184 : checkRun wideCheck 3 181=true := checkRun_join (p:=wideCheck) (s:=181) (n:=1) (m:=2) t181_182 t182_184
private theorem t184_185 : checkRun wideCheck 1 184=true := by decide +kernel
private theorem t185_186 : checkRun wideCheck 1 185=true := by decide +kernel
private theorem t186_187 : checkRun wideCheck 1 186=true := by decide +kernel
private theorem t185_187 : checkRun wideCheck 2 185=true := checkRun_join (p:=wideCheck) (s:=185) (n:=1) (m:=1) t185_186 t186_187
private theorem t184_187 : checkRun wideCheck 3 184=true := checkRun_join (p:=wideCheck) (s:=184) (n:=1) (m:=2) t184_185 t185_187
private theorem t181_187 : checkRun wideCheck 6 181=true := checkRun_join (p:=wideCheck) (s:=181) (n:=3) (m:=3) t181_184 t184_187
private theorem t187_188 : checkRun wideCheck 1 187=true := by decide +kernel
private theorem t188_189 : checkRun wideCheck 1 188=true := by decide +kernel
private theorem t189_190 : checkRun wideCheck 1 189=true := by decide +kernel
private theorem t188_190 : checkRun wideCheck 2 188=true := checkRun_join (p:=wideCheck) (s:=188) (n:=1) (m:=1) t188_189 t189_190
private theorem t187_190 : checkRun wideCheck 3 187=true := checkRun_join (p:=wideCheck) (s:=187) (n:=1) (m:=2) t187_188 t188_190
private theorem t190_191 : checkRun wideCheck 1 190=true := by decide +kernel
private theorem t191_192 : checkRun wideCheck 1 191=true := by decide +kernel
private theorem t192_193 : checkRun wideCheck 1 192=true := by decide +kernel
private theorem t191_193 : checkRun wideCheck 2 191=true := checkRun_join (p:=wideCheck) (s:=191) (n:=1) (m:=1) t191_192 t192_193
private theorem t190_193 : checkRun wideCheck 3 190=true := checkRun_join (p:=wideCheck) (s:=190) (n:=1) (m:=2) t190_191 t191_193
private theorem t187_193 : checkRun wideCheck 6 187=true := checkRun_join (p:=wideCheck) (s:=187) (n:=3) (m:=3) t187_190 t190_193
private theorem t181_193 : checkRun wideCheck 12 181=true := checkRun_join (p:=wideCheck) (s:=181) (n:=6) (m:=6) t181_187 t187_193
alias bound := t181_193
end ButheAnchor.Seven.Extended.Prime40Part15
