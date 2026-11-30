import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part22
private theorem t265_266 : checkRun wideCheck 1 265=true := by decide +kernel
private theorem t266_267 : checkRun wideCheck 1 266=true := by decide +kernel
private theorem t267_268 : checkRun wideCheck 1 267=true := by decide +kernel
private theorem t266_268 : checkRun wideCheck 2 266=true := checkRun_join (p:=wideCheck) (s:=266) (n:=1) (m:=1) t266_267 t267_268
private theorem t265_268 : checkRun wideCheck 3 265=true := checkRun_join (p:=wideCheck) (s:=265) (n:=1) (m:=2) t265_266 t266_268
private theorem t268_269 : checkRun wideCheck 1 268=true := by decide +kernel
private theorem t269_270 : checkRun wideCheck 1 269=true := by decide +kernel
private theorem t270_271 : checkRun wideCheck 1 270=true := by decide +kernel
private theorem t269_271 : checkRun wideCheck 2 269=true := checkRun_join (p:=wideCheck) (s:=269) (n:=1) (m:=1) t269_270 t270_271
private theorem t268_271 : checkRun wideCheck 3 268=true := checkRun_join (p:=wideCheck) (s:=268) (n:=1) (m:=2) t268_269 t269_271
private theorem t265_271 : checkRun wideCheck 6 265=true := checkRun_join (p:=wideCheck) (s:=265) (n:=3) (m:=3) t265_268 t268_271
private theorem t271_272 : checkRun wideCheck 1 271=true := by decide +kernel
private theorem t272_273 : checkRun wideCheck 1 272=true := by decide +kernel
private theorem t273_274 : checkRun wideCheck 1 273=true := by decide +kernel
private theorem t272_274 : checkRun wideCheck 2 272=true := checkRun_join (p:=wideCheck) (s:=272) (n:=1) (m:=1) t272_273 t273_274
private theorem t271_274 : checkRun wideCheck 3 271=true := checkRun_join (p:=wideCheck) (s:=271) (n:=1) (m:=2) t271_272 t272_274
private theorem t274_275 : checkRun wideCheck 1 274=true := by decide +kernel
private theorem t275_276 : checkRun wideCheck 1 275=true := by decide +kernel
private theorem t276_277 : checkRun wideCheck 1 276=true := by decide +kernel
private theorem t275_277 : checkRun wideCheck 2 275=true := checkRun_join (p:=wideCheck) (s:=275) (n:=1) (m:=1) t275_276 t276_277
private theorem t274_277 : checkRun wideCheck 3 274=true := checkRun_join (p:=wideCheck) (s:=274) (n:=1) (m:=2) t274_275 t275_277
private theorem t271_277 : checkRun wideCheck 6 271=true := checkRun_join (p:=wideCheck) (s:=271) (n:=3) (m:=3) t271_274 t274_277
private theorem t265_277 : checkRun wideCheck 12 265=true := checkRun_join (p:=wideCheck) (s:=265) (n:=6) (m:=6) t265_271 t271_277
alias bound := t265_277
end ButheAnchor.Seven.Extended.Prime40Part22
