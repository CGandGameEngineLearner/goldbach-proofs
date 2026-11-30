import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part21
private theorem t253_254 : checkRun wideCheck 1 253=true := by decide +kernel
private theorem t254_255 : checkRun wideCheck 1 254=true := by decide +kernel
private theorem t255_256 : checkRun wideCheck 1 255=true := by decide +kernel
private theorem t254_256 : checkRun wideCheck 2 254=true := checkRun_join (p:=wideCheck) (s:=254) (n:=1) (m:=1) t254_255 t255_256
private theorem t253_256 : checkRun wideCheck 3 253=true := checkRun_join (p:=wideCheck) (s:=253) (n:=1) (m:=2) t253_254 t254_256
private theorem t256_257 : checkRun wideCheck 1 256=true := by decide +kernel
private theorem t257_258 : checkRun wideCheck 1 257=true := by decide +kernel
private theorem t258_259 : checkRun wideCheck 1 258=true := by decide +kernel
private theorem t257_259 : checkRun wideCheck 2 257=true := checkRun_join (p:=wideCheck) (s:=257) (n:=1) (m:=1) t257_258 t258_259
private theorem t256_259 : checkRun wideCheck 3 256=true := checkRun_join (p:=wideCheck) (s:=256) (n:=1) (m:=2) t256_257 t257_259
private theorem t253_259 : checkRun wideCheck 6 253=true := checkRun_join (p:=wideCheck) (s:=253) (n:=3) (m:=3) t253_256 t256_259
private theorem t259_260 : checkRun wideCheck 1 259=true := by decide +kernel
private theorem t260_261 : checkRun wideCheck 1 260=true := by decide +kernel
private theorem t261_262 : checkRun wideCheck 1 261=true := by decide +kernel
private theorem t260_262 : checkRun wideCheck 2 260=true := checkRun_join (p:=wideCheck) (s:=260) (n:=1) (m:=1) t260_261 t261_262
private theorem t259_262 : checkRun wideCheck 3 259=true := checkRun_join (p:=wideCheck) (s:=259) (n:=1) (m:=2) t259_260 t260_262
private theorem t262_263 : checkRun wideCheck 1 262=true := by decide +kernel
private theorem t263_264 : checkRun wideCheck 1 263=true := by decide +kernel
private theorem t264_265 : checkRun wideCheck 1 264=true := by decide +kernel
private theorem t263_265 : checkRun wideCheck 2 263=true := checkRun_join (p:=wideCheck) (s:=263) (n:=1) (m:=1) t263_264 t264_265
private theorem t262_265 : checkRun wideCheck 3 262=true := checkRun_join (p:=wideCheck) (s:=262) (n:=1) (m:=2) t262_263 t263_265
private theorem t259_265 : checkRun wideCheck 6 259=true := checkRun_join (p:=wideCheck) (s:=259) (n:=3) (m:=3) t259_262 t262_265
private theorem t253_265 : checkRun wideCheck 12 253=true := checkRun_join (p:=wideCheck) (s:=253) (n:=6) (m:=6) t253_259 t259_265
alias bound := t253_265
end ButheAnchor.Seven.Extended.Prime40Part21
