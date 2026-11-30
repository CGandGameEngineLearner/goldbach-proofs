import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part05
private theorem t61_62 : checkRun wideCheck 1 61=true := by decide +kernel
private theorem t62_63 : checkRun wideCheck 1 62=true := by decide +kernel
private theorem t63_64 : checkRun wideCheck 1 63=true := by decide +kernel
private theorem t62_64 : checkRun wideCheck 2 62=true := checkRun_join (p:=wideCheck) (s:=62) (n:=1) (m:=1) t62_63 t63_64
private theorem t61_64 : checkRun wideCheck 3 61=true := checkRun_join (p:=wideCheck) (s:=61) (n:=1) (m:=2) t61_62 t62_64
private theorem t64_65 : checkRun wideCheck 1 64=true := by decide +kernel
private theorem t65_66 : checkRun wideCheck 1 65=true := by decide +kernel
private theorem t66_67 : checkRun wideCheck 1 66=true := by decide +kernel
private theorem t65_67 : checkRun wideCheck 2 65=true := checkRun_join (p:=wideCheck) (s:=65) (n:=1) (m:=1) t65_66 t66_67
private theorem t64_67 : checkRun wideCheck 3 64=true := checkRun_join (p:=wideCheck) (s:=64) (n:=1) (m:=2) t64_65 t65_67
private theorem t61_67 : checkRun wideCheck 6 61=true := checkRun_join (p:=wideCheck) (s:=61) (n:=3) (m:=3) t61_64 t64_67
private theorem t67_68 : checkRun wideCheck 1 67=true := by decide +kernel
private theorem t68_69 : checkRun wideCheck 1 68=true := by decide +kernel
private theorem t69_70 : checkRun wideCheck 1 69=true := by decide +kernel
private theorem t68_70 : checkRun wideCheck 2 68=true := checkRun_join (p:=wideCheck) (s:=68) (n:=1) (m:=1) t68_69 t69_70
private theorem t67_70 : checkRun wideCheck 3 67=true := checkRun_join (p:=wideCheck) (s:=67) (n:=1) (m:=2) t67_68 t68_70
private theorem t70_71 : checkRun wideCheck 1 70=true := by decide +kernel
private theorem t71_72 : checkRun wideCheck 1 71=true := by decide +kernel
private theorem t72_73 : checkRun wideCheck 1 72=true := by decide +kernel
private theorem t71_73 : checkRun wideCheck 2 71=true := checkRun_join (p:=wideCheck) (s:=71) (n:=1) (m:=1) t71_72 t72_73
private theorem t70_73 : checkRun wideCheck 3 70=true := checkRun_join (p:=wideCheck) (s:=70) (n:=1) (m:=2) t70_71 t71_73
private theorem t67_73 : checkRun wideCheck 6 67=true := checkRun_join (p:=wideCheck) (s:=67) (n:=3) (m:=3) t67_70 t70_73
private theorem t61_73 : checkRun wideCheck 12 61=true := checkRun_join (p:=wideCheck) (s:=61) (n:=6) (m:=6) t61_67 t67_73
alias bound := t61_73
end ButheAnchor.Seven.Extended.Prime40Part05
