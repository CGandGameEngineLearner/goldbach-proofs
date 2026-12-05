import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part17
private theorem t205_206 : checkRun wideCheck 1 205=true := by decide +kernel
private theorem t206_207 : checkRun wideCheck 1 206=true := by decide +kernel
private theorem t207_208 : checkRun wideCheck 1 207=true := by decide +kernel
private theorem t206_208 : checkRun wideCheck 2 206=true := checkRun_join (p:=wideCheck) (s:=206) (n:=1) (m:=1) t206_207 t207_208
private theorem t205_208 : checkRun wideCheck 3 205=true := checkRun_join (p:=wideCheck) (s:=205) (n:=1) (m:=2) t205_206 t206_208
private theorem t208_209 : checkRun wideCheck 1 208=true := by decide +kernel
private theorem t209_210 : checkRun wideCheck 1 209=true := by decide +kernel
private theorem t210_211 : checkRun wideCheck 1 210=true := by decide +kernel
private theorem t209_211 : checkRun wideCheck 2 209=true := checkRun_join (p:=wideCheck) (s:=209) (n:=1) (m:=1) t209_210 t210_211
private theorem t208_211 : checkRun wideCheck 3 208=true := checkRun_join (p:=wideCheck) (s:=208) (n:=1) (m:=2) t208_209 t209_211
private theorem t205_211 : checkRun wideCheck 6 205=true := checkRun_join (p:=wideCheck) (s:=205) (n:=3) (m:=3) t205_208 t208_211
private theorem t211_212 : checkRun wideCheck 1 211=true := by decide +kernel
private theorem t212_213 : checkRun wideCheck 1 212=true := by decide +kernel
private theorem t213_214 : checkRun wideCheck 1 213=true := by decide +kernel
private theorem t212_214 : checkRun wideCheck 2 212=true := checkRun_join (p:=wideCheck) (s:=212) (n:=1) (m:=1) t212_213 t213_214
private theorem t211_214 : checkRun wideCheck 3 211=true := checkRun_join (p:=wideCheck) (s:=211) (n:=1) (m:=2) t211_212 t212_214
private theorem t214_215 : checkRun wideCheck 1 214=true := by decide +kernel
private theorem t215_216 : checkRun wideCheck 1 215=true := by decide +kernel
private theorem t216_217 : checkRun wideCheck 1 216=true := by decide +kernel
private theorem t215_217 : checkRun wideCheck 2 215=true := checkRun_join (p:=wideCheck) (s:=215) (n:=1) (m:=1) t215_216 t216_217
private theorem t214_217 : checkRun wideCheck 3 214=true := checkRun_join (p:=wideCheck) (s:=214) (n:=1) (m:=2) t214_215 t215_217
private theorem t211_217 : checkRun wideCheck 6 211=true := checkRun_join (p:=wideCheck) (s:=211) (n:=3) (m:=3) t211_214 t214_217
private theorem t205_217 : checkRun wideCheck 12 205=true := checkRun_join (p:=wideCheck) (s:=205) (n:=6) (m:=6) t205_211 t211_217
alias bound := t205_217
end ButheAnchor.Seven.Extended.Prime40Part17
