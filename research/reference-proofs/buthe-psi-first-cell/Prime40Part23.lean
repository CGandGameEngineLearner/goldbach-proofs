import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part23
private theorem t277_278 : checkRun wideCheck 1 277=true := by decide +kernel
private theorem t278_279 : checkRun wideCheck 1 278=true := by decide +kernel
private theorem t279_280 : checkRun wideCheck 1 279=true := by decide +kernel
private theorem t278_280 : checkRun wideCheck 2 278=true := checkRun_join (p:=wideCheck) (s:=278) (n:=1) (m:=1) t278_279 t279_280
private theorem t277_280 : checkRun wideCheck 3 277=true := checkRun_join (p:=wideCheck) (s:=277) (n:=1) (m:=2) t277_278 t278_280
private theorem t280_281 : checkRun wideCheck 1 280=true := by decide +kernel
private theorem t281_282 : checkRun wideCheck 1 281=true := by decide +kernel
private theorem t282_283 : checkRun wideCheck 1 282=true := by decide +kernel
private theorem t281_283 : checkRun wideCheck 2 281=true := checkRun_join (p:=wideCheck) (s:=281) (n:=1) (m:=1) t281_282 t282_283
private theorem t280_283 : checkRun wideCheck 3 280=true := checkRun_join (p:=wideCheck) (s:=280) (n:=1) (m:=2) t280_281 t281_283
private theorem t277_283 : checkRun wideCheck 6 277=true := checkRun_join (p:=wideCheck) (s:=277) (n:=3) (m:=3) t277_280 t280_283
private theorem t283_284 : checkRun wideCheck 1 283=true := by decide +kernel
private theorem t284_285 : checkRun wideCheck 1 284=true := by decide +kernel
private theorem t285_286 : checkRun wideCheck 1 285=true := by decide +kernel
private theorem t284_286 : checkRun wideCheck 2 284=true := checkRun_join (p:=wideCheck) (s:=284) (n:=1) (m:=1) t284_285 t285_286
private theorem t283_286 : checkRun wideCheck 3 283=true := checkRun_join (p:=wideCheck) (s:=283) (n:=1) (m:=2) t283_284 t284_286
private theorem t286_287 : checkRun wideCheck 1 286=true := by decide +kernel
private theorem t287_288 : checkRun wideCheck 1 287=true := by decide +kernel
private theorem t288_289 : checkRun wideCheck 1 288=true := by decide +kernel
private theorem t287_289 : checkRun wideCheck 2 287=true := checkRun_join (p:=wideCheck) (s:=287) (n:=1) (m:=1) t287_288 t288_289
private theorem t286_289 : checkRun wideCheck 3 286=true := checkRun_join (p:=wideCheck) (s:=286) (n:=1) (m:=2) t286_287 t287_289
private theorem t283_289 : checkRun wideCheck 6 283=true := checkRun_join (p:=wideCheck) (s:=283) (n:=3) (m:=3) t283_286 t286_289
private theorem t277_289 : checkRun wideCheck 12 277=true := checkRun_join (p:=wideCheck) (s:=277) (n:=6) (m:=6) t277_283 t283_289
alias bound := t277_289
end ButheAnchor.Seven.Extended.Prime40Part23
