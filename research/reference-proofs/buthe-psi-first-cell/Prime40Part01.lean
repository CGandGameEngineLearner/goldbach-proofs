import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part01
private theorem t13_14 : checkRun wideCheck 1 13=true := by decide +kernel
private theorem t14_15 : checkRun wideCheck 1 14=true := by decide +kernel
private theorem t15_16 : checkRun wideCheck 1 15=true := by decide +kernel
private theorem t14_16 : checkRun wideCheck 2 14=true := checkRun_join (p:=wideCheck) (s:=14) (n:=1) (m:=1) t14_15 t15_16
private theorem t13_16 : checkRun wideCheck 3 13=true := checkRun_join (p:=wideCheck) (s:=13) (n:=1) (m:=2) t13_14 t14_16
private theorem t16_17 : checkRun wideCheck 1 16=true := by decide +kernel
private theorem t17_18 : checkRun wideCheck 1 17=true := by decide +kernel
private theorem t18_19 : checkRun wideCheck 1 18=true := by decide +kernel
private theorem t17_19 : checkRun wideCheck 2 17=true := checkRun_join (p:=wideCheck) (s:=17) (n:=1) (m:=1) t17_18 t18_19
private theorem t16_19 : checkRun wideCheck 3 16=true := checkRun_join (p:=wideCheck) (s:=16) (n:=1) (m:=2) t16_17 t17_19
private theorem t13_19 : checkRun wideCheck 6 13=true := checkRun_join (p:=wideCheck) (s:=13) (n:=3) (m:=3) t13_16 t16_19
private theorem t19_20 : checkRun wideCheck 1 19=true := by decide +kernel
private theorem t20_21 : checkRun wideCheck 1 20=true := by decide +kernel
private theorem t21_22 : checkRun wideCheck 1 21=true := by decide +kernel
private theorem t20_22 : checkRun wideCheck 2 20=true := checkRun_join (p:=wideCheck) (s:=20) (n:=1) (m:=1) t20_21 t21_22
private theorem t19_22 : checkRun wideCheck 3 19=true := checkRun_join (p:=wideCheck) (s:=19) (n:=1) (m:=2) t19_20 t20_22
private theorem t22_23 : checkRun wideCheck 1 22=true := by decide +kernel
private theorem t23_24 : checkRun wideCheck 1 23=true := by decide +kernel
private theorem t24_25 : checkRun wideCheck 1 24=true := by decide +kernel
private theorem t23_25 : checkRun wideCheck 2 23=true := checkRun_join (p:=wideCheck) (s:=23) (n:=1) (m:=1) t23_24 t24_25
private theorem t22_25 : checkRun wideCheck 3 22=true := checkRun_join (p:=wideCheck) (s:=22) (n:=1) (m:=2) t22_23 t23_25
private theorem t19_25 : checkRun wideCheck 6 19=true := checkRun_join (p:=wideCheck) (s:=19) (n:=3) (m:=3) t19_22 t22_25
private theorem t13_25 : checkRun wideCheck 12 13=true := checkRun_join (p:=wideCheck) (s:=13) (n:=6) (m:=6) t13_19 t19_25
alias bound := t13_25
end ButheAnchor.Seven.Extended.Prime40Part01
