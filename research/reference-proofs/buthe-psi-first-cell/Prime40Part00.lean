import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part00
private theorem t1_2 : checkRun wideCheck 1 1=true := by decide +kernel
private theorem t2_3 : checkRun wideCheck 1 2=true := by decide +kernel
private theorem t3_4 : checkRun wideCheck 1 3=true := by decide +kernel
private theorem t2_4 : checkRun wideCheck 2 2=true := checkRun_join (p:=wideCheck) (s:=2) (n:=1) (m:=1) t2_3 t3_4
private theorem t1_4 : checkRun wideCheck 3 1=true := checkRun_join (p:=wideCheck) (s:=1) (n:=1) (m:=2) t1_2 t2_4
private theorem t4_5 : checkRun wideCheck 1 4=true := by decide +kernel
private theorem t5_6 : checkRun wideCheck 1 5=true := by decide +kernel
private theorem t6_7 : checkRun wideCheck 1 6=true := by decide +kernel
private theorem t5_7 : checkRun wideCheck 2 5=true := checkRun_join (p:=wideCheck) (s:=5) (n:=1) (m:=1) t5_6 t6_7
private theorem t4_7 : checkRun wideCheck 3 4=true := checkRun_join (p:=wideCheck) (s:=4) (n:=1) (m:=2) t4_5 t5_7
private theorem t1_7 : checkRun wideCheck 6 1=true := checkRun_join (p:=wideCheck) (s:=1) (n:=3) (m:=3) t1_4 t4_7
private theorem t7_8 : checkRun wideCheck 1 7=true := by decide +kernel
private theorem t8_9 : checkRun wideCheck 1 8=true := by decide +kernel
private theorem t9_10 : checkRun wideCheck 1 9=true := by decide +kernel
private theorem t8_10 : checkRun wideCheck 2 8=true := checkRun_join (p:=wideCheck) (s:=8) (n:=1) (m:=1) t8_9 t9_10
private theorem t7_10 : checkRun wideCheck 3 7=true := checkRun_join (p:=wideCheck) (s:=7) (n:=1) (m:=2) t7_8 t8_10
private theorem t10_11 : checkRun wideCheck 1 10=true := by decide +kernel
private theorem t11_12 : checkRun wideCheck 1 11=true := by decide +kernel
private theorem t12_13 : checkRun wideCheck 1 12=true := by decide +kernel
private theorem t11_13 : checkRun wideCheck 2 11=true := checkRun_join (p:=wideCheck) (s:=11) (n:=1) (m:=1) t11_12 t12_13
private theorem t10_13 : checkRun wideCheck 3 10=true := checkRun_join (p:=wideCheck) (s:=10) (n:=1) (m:=2) t10_11 t11_13
private theorem t7_13 : checkRun wideCheck 6 7=true := checkRun_join (p:=wideCheck) (s:=7) (n:=3) (m:=3) t7_10 t10_13
private theorem t1_13 : checkRun wideCheck 12 1=true := checkRun_join (p:=wideCheck) (s:=1) (n:=6) (m:=6) t1_7 t7_13
alias bound := t1_13
end ButheAnchor.Seven.Extended.Prime40Part00
