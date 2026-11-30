import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part02
private theorem t25_26 : checkRun wideCheck 1 25=true := by decide +kernel
private theorem t26_27 : checkRun wideCheck 1 26=true := by decide +kernel
private theorem t27_28 : checkRun wideCheck 1 27=true := by decide +kernel
private theorem t26_28 : checkRun wideCheck 2 26=true := checkRun_join (p:=wideCheck) (s:=26) (n:=1) (m:=1) t26_27 t27_28
private theorem t25_28 : checkRun wideCheck 3 25=true := checkRun_join (p:=wideCheck) (s:=25) (n:=1) (m:=2) t25_26 t26_28
private theorem t28_29 : checkRun wideCheck 1 28=true := by decide +kernel
private theorem t29_30 : checkRun wideCheck 1 29=true := by decide +kernel
private theorem t30_31 : checkRun wideCheck 1 30=true := by decide +kernel
private theorem t29_31 : checkRun wideCheck 2 29=true := checkRun_join (p:=wideCheck) (s:=29) (n:=1) (m:=1) t29_30 t30_31
private theorem t28_31 : checkRun wideCheck 3 28=true := checkRun_join (p:=wideCheck) (s:=28) (n:=1) (m:=2) t28_29 t29_31
private theorem t25_31 : checkRun wideCheck 6 25=true := checkRun_join (p:=wideCheck) (s:=25) (n:=3) (m:=3) t25_28 t28_31
private theorem t31_32 : checkRun wideCheck 1 31=true := by decide +kernel
private theorem t32_33 : checkRun wideCheck 1 32=true := by decide +kernel
private theorem t33_34 : checkRun wideCheck 1 33=true := by decide +kernel
private theorem t32_34 : checkRun wideCheck 2 32=true := checkRun_join (p:=wideCheck) (s:=32) (n:=1) (m:=1) t32_33 t33_34
private theorem t31_34 : checkRun wideCheck 3 31=true := checkRun_join (p:=wideCheck) (s:=31) (n:=1) (m:=2) t31_32 t32_34
private theorem t34_35 : checkRun wideCheck 1 34=true := by decide +kernel
private theorem t35_36 : checkRun wideCheck 1 35=true := by decide +kernel
private theorem t36_37 : checkRun wideCheck 1 36=true := by decide +kernel
private theorem t35_37 : checkRun wideCheck 2 35=true := checkRun_join (p:=wideCheck) (s:=35) (n:=1) (m:=1) t35_36 t36_37
private theorem t34_37 : checkRun wideCheck 3 34=true := checkRun_join (p:=wideCheck) (s:=34) (n:=1) (m:=2) t34_35 t35_37
private theorem t31_37 : checkRun wideCheck 6 31=true := checkRun_join (p:=wideCheck) (s:=31) (n:=3) (m:=3) t31_34 t34_37
private theorem t25_37 : checkRun wideCheck 12 25=true := checkRun_join (p:=wideCheck) (s:=25) (n:=6) (m:=6) t25_31 t31_37
alias bound := t25_37
end ButheAnchor.Seven.Extended.Prime40Part02
