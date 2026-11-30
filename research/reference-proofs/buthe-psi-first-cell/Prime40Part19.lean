import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part19
private theorem t229_230 : checkRun wideCheck 1 229=true := by decide +kernel
private theorem t230_231 : checkRun wideCheck 1 230=true := by decide +kernel
private theorem t231_232 : checkRun wideCheck 1 231=true := by decide +kernel
private theorem t230_232 : checkRun wideCheck 2 230=true := checkRun_join (p:=wideCheck) (s:=230) (n:=1) (m:=1) t230_231 t231_232
private theorem t229_232 : checkRun wideCheck 3 229=true := checkRun_join (p:=wideCheck) (s:=229) (n:=1) (m:=2) t229_230 t230_232
private theorem t232_233 : checkRun wideCheck 1 232=true := by decide +kernel
private theorem t233_234 : checkRun wideCheck 1 233=true := by decide +kernel
private theorem t234_235 : checkRun wideCheck 1 234=true := by decide +kernel
private theorem t233_235 : checkRun wideCheck 2 233=true := checkRun_join (p:=wideCheck) (s:=233) (n:=1) (m:=1) t233_234 t234_235
private theorem t232_235 : checkRun wideCheck 3 232=true := checkRun_join (p:=wideCheck) (s:=232) (n:=1) (m:=2) t232_233 t233_235
private theorem t229_235 : checkRun wideCheck 6 229=true := checkRun_join (p:=wideCheck) (s:=229) (n:=3) (m:=3) t229_232 t232_235
private theorem t235_236 : checkRun wideCheck 1 235=true := by decide +kernel
private theorem t236_237 : checkRun wideCheck 1 236=true := by decide +kernel
private theorem t237_238 : checkRun wideCheck 1 237=true := by decide +kernel
private theorem t236_238 : checkRun wideCheck 2 236=true := checkRun_join (p:=wideCheck) (s:=236) (n:=1) (m:=1) t236_237 t237_238
private theorem t235_238 : checkRun wideCheck 3 235=true := checkRun_join (p:=wideCheck) (s:=235) (n:=1) (m:=2) t235_236 t236_238
private theorem t238_239 : checkRun wideCheck 1 238=true := by decide +kernel
private theorem t239_240 : checkRun wideCheck 1 239=true := by decide +kernel
private theorem t240_241 : checkRun wideCheck 1 240=true := by decide +kernel
private theorem t239_241 : checkRun wideCheck 2 239=true := checkRun_join (p:=wideCheck) (s:=239) (n:=1) (m:=1) t239_240 t240_241
private theorem t238_241 : checkRun wideCheck 3 238=true := checkRun_join (p:=wideCheck) (s:=238) (n:=1) (m:=2) t238_239 t239_241
private theorem t235_241 : checkRun wideCheck 6 235=true := checkRun_join (p:=wideCheck) (s:=235) (n:=3) (m:=3) t235_238 t238_241
private theorem t229_241 : checkRun wideCheck 12 229=true := checkRun_join (p:=wideCheck) (s:=229) (n:=6) (m:=6) t229_235 t235_241
alias bound := t229_241
end ButheAnchor.Seven.Extended.Prime40Part19
