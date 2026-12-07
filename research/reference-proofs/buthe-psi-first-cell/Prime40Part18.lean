import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part18
private theorem t217_218 : checkRun wideCheck 1 217=true := by decide +kernel
private theorem t218_219 : checkRun wideCheck 1 218=true := by decide +kernel
private theorem t219_220 : checkRun wideCheck 1 219=true := by decide +kernel
private theorem t218_220 : checkRun wideCheck 2 218=true := checkRun_join (p:=wideCheck) (s:=218) (n:=1) (m:=1) t218_219 t219_220
private theorem t217_220 : checkRun wideCheck 3 217=true := checkRun_join (p:=wideCheck) (s:=217) (n:=1) (m:=2) t217_218 t218_220
private theorem t220_221 : checkRun wideCheck 1 220=true := by decide +kernel
private theorem t221_222 : checkRun wideCheck 1 221=true := by decide +kernel
private theorem t222_223 : checkRun wideCheck 1 222=true := by decide +kernel
private theorem t221_223 : checkRun wideCheck 2 221=true := checkRun_join (p:=wideCheck) (s:=221) (n:=1) (m:=1) t221_222 t222_223
private theorem t220_223 : checkRun wideCheck 3 220=true := checkRun_join (p:=wideCheck) (s:=220) (n:=1) (m:=2) t220_221 t221_223
private theorem t217_223 : checkRun wideCheck 6 217=true := checkRun_join (p:=wideCheck) (s:=217) (n:=3) (m:=3) t217_220 t220_223
private theorem t223_224 : checkRun wideCheck 1 223=true := by decide +kernel
private theorem t224_225 : checkRun wideCheck 1 224=true := by decide +kernel
private theorem t225_226 : checkRun wideCheck 1 225=true := by decide +kernel
private theorem t224_226 : checkRun wideCheck 2 224=true := checkRun_join (p:=wideCheck) (s:=224) (n:=1) (m:=1) t224_225 t225_226
private theorem t223_226 : checkRun wideCheck 3 223=true := checkRun_join (p:=wideCheck) (s:=223) (n:=1) (m:=2) t223_224 t224_226
private theorem t226_227 : checkRun wideCheck 1 226=true := by decide +kernel
private theorem t227_228 : checkRun wideCheck 1 227=true := by decide +kernel
private theorem t228_229 : checkRun wideCheck 1 228=true := by decide +kernel
private theorem t227_229 : checkRun wideCheck 2 227=true := checkRun_join (p:=wideCheck) (s:=227) (n:=1) (m:=1) t227_228 t228_229
private theorem t226_229 : checkRun wideCheck 3 226=true := checkRun_join (p:=wideCheck) (s:=226) (n:=1) (m:=2) t226_227 t227_229
private theorem t223_229 : checkRun wideCheck 6 223=true := checkRun_join (p:=wideCheck) (s:=223) (n:=3) (m:=3) t223_226 t226_229
private theorem t217_229 : checkRun wideCheck 12 217=true := checkRun_join (p:=wideCheck) (s:=217) (n:=6) (m:=6) t217_223 t223_229
alias bound := t217_229
end ButheAnchor.Seven.Extended.Prime40Part18
