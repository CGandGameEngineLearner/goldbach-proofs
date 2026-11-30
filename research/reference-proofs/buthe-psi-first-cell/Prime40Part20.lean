import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part20
private theorem t241_242 : checkRun wideCheck 1 241=true := by decide +kernel
private theorem t242_243 : checkRun wideCheck 1 242=true := by decide +kernel
private theorem t243_244 : checkRun wideCheck 1 243=true := by decide +kernel
private theorem t242_244 : checkRun wideCheck 2 242=true := checkRun_join (p:=wideCheck) (s:=242) (n:=1) (m:=1) t242_243 t243_244
private theorem t241_244 : checkRun wideCheck 3 241=true := checkRun_join (p:=wideCheck) (s:=241) (n:=1) (m:=2) t241_242 t242_244
private theorem t244_245 : checkRun wideCheck 1 244=true := by decide +kernel
private theorem t245_246 : checkRun wideCheck 1 245=true := by decide +kernel
private theorem t246_247 : checkRun wideCheck 1 246=true := by decide +kernel
private theorem t245_247 : checkRun wideCheck 2 245=true := checkRun_join (p:=wideCheck) (s:=245) (n:=1) (m:=1) t245_246 t246_247
private theorem t244_247 : checkRun wideCheck 3 244=true := checkRun_join (p:=wideCheck) (s:=244) (n:=1) (m:=2) t244_245 t245_247
private theorem t241_247 : checkRun wideCheck 6 241=true := checkRun_join (p:=wideCheck) (s:=241) (n:=3) (m:=3) t241_244 t244_247
private theorem t247_248 : checkRun wideCheck 1 247=true := by decide +kernel
private theorem t248_249 : checkRun wideCheck 1 248=true := by decide +kernel
private theorem t249_250 : checkRun wideCheck 1 249=true := by decide +kernel
private theorem t248_250 : checkRun wideCheck 2 248=true := checkRun_join (p:=wideCheck) (s:=248) (n:=1) (m:=1) t248_249 t249_250
private theorem t247_250 : checkRun wideCheck 3 247=true := checkRun_join (p:=wideCheck) (s:=247) (n:=1) (m:=2) t247_248 t248_250
private theorem t250_251 : checkRun wideCheck 1 250=true := by decide +kernel
private theorem t251_252 : checkRun wideCheck 1 251=true := by decide +kernel
private theorem t252_253 : checkRun wideCheck 1 252=true := by decide +kernel
private theorem t251_253 : checkRun wideCheck 2 251=true := checkRun_join (p:=wideCheck) (s:=251) (n:=1) (m:=1) t251_252 t252_253
private theorem t250_253 : checkRun wideCheck 3 250=true := checkRun_join (p:=wideCheck) (s:=250) (n:=1) (m:=2) t250_251 t251_253
private theorem t247_253 : checkRun wideCheck 6 247=true := checkRun_join (p:=wideCheck) (s:=247) (n:=3) (m:=3) t247_250 t250_253
private theorem t241_253 : checkRun wideCheck 12 241=true := checkRun_join (p:=wideCheck) (s:=241) (n:=6) (m:=6) t241_247 t247_253
alias bound := t241_253
end ButheAnchor.Seven.Extended.Prime40Part20
