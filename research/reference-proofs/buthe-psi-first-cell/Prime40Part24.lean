import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part24
private theorem t289_290 : checkRun wideCheck 1 289=true := by decide +kernel
private theorem t290_291 : checkRun wideCheck 1 290=true := by decide +kernel
private theorem t291_292 : checkRun wideCheck 1 291=true := by decide +kernel
private theorem t290_292 : checkRun wideCheck 2 290=true := checkRun_join (p:=wideCheck) (s:=290) (n:=1) (m:=1) t290_291 t291_292
private theorem t289_292 : checkRun wideCheck 3 289=true := checkRun_join (p:=wideCheck) (s:=289) (n:=1) (m:=2) t289_290 t290_292
private theorem t292_293 : checkRun wideCheck 1 292=true := by decide +kernel
private theorem t293_294 : checkRun wideCheck 1 293=true := by decide +kernel
private theorem t294_295 : checkRun wideCheck 1 294=true := by decide +kernel
private theorem t293_295 : checkRun wideCheck 2 293=true := checkRun_join (p:=wideCheck) (s:=293) (n:=1) (m:=1) t293_294 t294_295
private theorem t292_295 : checkRun wideCheck 3 292=true := checkRun_join (p:=wideCheck) (s:=292) (n:=1) (m:=2) t292_293 t293_295
private theorem t289_295 : checkRun wideCheck 6 289=true := checkRun_join (p:=wideCheck) (s:=289) (n:=3) (m:=3) t289_292 t292_295
alias bound := t289_295
end ButheAnchor.Seven.Extended.Prime40Part24
