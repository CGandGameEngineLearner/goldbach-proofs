import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part04
private theorem t49_50 : checkRun wideCheck 1 49=true := by decide +kernel
private theorem t50_51 : checkRun wideCheck 1 50=true := by decide +kernel
private theorem t51_52 : checkRun wideCheck 1 51=true := by decide +kernel
private theorem t50_52 : checkRun wideCheck 2 50=true := checkRun_join (p:=wideCheck) (s:=50) (n:=1) (m:=1) t50_51 t51_52
private theorem t49_52 : checkRun wideCheck 3 49=true := checkRun_join (p:=wideCheck) (s:=49) (n:=1) (m:=2) t49_50 t50_52
private theorem t52_53 : checkRun wideCheck 1 52=true := by decide +kernel
private theorem t53_54 : checkRun wideCheck 1 53=true := by decide +kernel
private theorem t54_55 : checkRun wideCheck 1 54=true := by decide +kernel
private theorem t53_55 : checkRun wideCheck 2 53=true := checkRun_join (p:=wideCheck) (s:=53) (n:=1) (m:=1) t53_54 t54_55
private theorem t52_55 : checkRun wideCheck 3 52=true := checkRun_join (p:=wideCheck) (s:=52) (n:=1) (m:=2) t52_53 t53_55
private theorem t49_55 : checkRun wideCheck 6 49=true := checkRun_join (p:=wideCheck) (s:=49) (n:=3) (m:=3) t49_52 t52_55
private theorem t55_56 : checkRun wideCheck 1 55=true := by decide +kernel
private theorem t56_57 : checkRun wideCheck 1 56=true := by decide +kernel
private theorem t57_58 : checkRun wideCheck 1 57=true := by decide +kernel
private theorem t56_58 : checkRun wideCheck 2 56=true := checkRun_join (p:=wideCheck) (s:=56) (n:=1) (m:=1) t56_57 t57_58
private theorem t55_58 : checkRun wideCheck 3 55=true := checkRun_join (p:=wideCheck) (s:=55) (n:=1) (m:=2) t55_56 t56_58
private theorem t58_59 : checkRun wideCheck 1 58=true := by decide +kernel
private theorem t59_60 : checkRun wideCheck 1 59=true := by decide +kernel
private theorem t60_61 : checkRun wideCheck 1 60=true := by decide +kernel
private theorem t59_61 : checkRun wideCheck 2 59=true := checkRun_join (p:=wideCheck) (s:=59) (n:=1) (m:=1) t59_60 t60_61
private theorem t58_61 : checkRun wideCheck 3 58=true := checkRun_join (p:=wideCheck) (s:=58) (n:=1) (m:=2) t58_59 t59_61
private theorem t55_61 : checkRun wideCheck 6 55=true := checkRun_join (p:=wideCheck) (s:=55) (n:=3) (m:=3) t55_58 t58_61
private theorem t49_61 : checkRun wideCheck 12 49=true := checkRun_join (p:=wideCheck) (s:=49) (n:=6) (m:=6) t49_55 t55_61
alias bound := t49_61
end ButheAnchor.Seven.Extended.Prime40Part04
