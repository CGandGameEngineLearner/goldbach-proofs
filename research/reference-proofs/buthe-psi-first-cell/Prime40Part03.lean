import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part03
private theorem t37_38 : checkRun wideCheck 1 37=true := by decide +kernel
private theorem t38_39 : checkRun wideCheck 1 38=true := by decide +kernel
private theorem t39_40 : checkRun wideCheck 1 39=true := by decide +kernel
private theorem t38_40 : checkRun wideCheck 2 38=true := checkRun_join (p:=wideCheck) (s:=38) (n:=1) (m:=1) t38_39 t39_40
private theorem t37_40 : checkRun wideCheck 3 37=true := checkRun_join (p:=wideCheck) (s:=37) (n:=1) (m:=2) t37_38 t38_40
private theorem t40_41 : checkRun wideCheck 1 40=true := by decide +kernel
private theorem t41_42 : checkRun wideCheck 1 41=true := by decide +kernel
private theorem t42_43 : checkRun wideCheck 1 42=true := by decide +kernel
private theorem t41_43 : checkRun wideCheck 2 41=true := checkRun_join (p:=wideCheck) (s:=41) (n:=1) (m:=1) t41_42 t42_43
private theorem t40_43 : checkRun wideCheck 3 40=true := checkRun_join (p:=wideCheck) (s:=40) (n:=1) (m:=2) t40_41 t41_43
private theorem t37_43 : checkRun wideCheck 6 37=true := checkRun_join (p:=wideCheck) (s:=37) (n:=3) (m:=3) t37_40 t40_43
private theorem t43_44 : checkRun wideCheck 1 43=true := by decide +kernel
private theorem t44_45 : checkRun wideCheck 1 44=true := by decide +kernel
private theorem t45_46 : checkRun wideCheck 1 45=true := by decide +kernel
private theorem t44_46 : checkRun wideCheck 2 44=true := checkRun_join (p:=wideCheck) (s:=44) (n:=1) (m:=1) t44_45 t45_46
private theorem t43_46 : checkRun wideCheck 3 43=true := checkRun_join (p:=wideCheck) (s:=43) (n:=1) (m:=2) t43_44 t44_46
private theorem t46_47 : checkRun wideCheck 1 46=true := by decide +kernel
private theorem t47_48 : checkRun wideCheck 1 47=true := by decide +kernel
private theorem t48_49 : checkRun wideCheck 1 48=true := by decide +kernel
private theorem t47_49 : checkRun wideCheck 2 47=true := checkRun_join (p:=wideCheck) (s:=47) (n:=1) (m:=1) t47_48 t48_49
private theorem t46_49 : checkRun wideCheck 3 46=true := checkRun_join (p:=wideCheck) (s:=46) (n:=1) (m:=2) t46_47 t47_49
private theorem t43_49 : checkRun wideCheck 6 43=true := checkRun_join (p:=wideCheck) (s:=43) (n:=3) (m:=3) t43_46 t46_49
private theorem t37_49 : checkRun wideCheck 12 37=true := checkRun_join (p:=wideCheck) (s:=37) (n:=6) (m:=6) t37_43 t43_49
alias bound := t37_49
end ButheAnchor.Seven.Extended.Prime40Part03
