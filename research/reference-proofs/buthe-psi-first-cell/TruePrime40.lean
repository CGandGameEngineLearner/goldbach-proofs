import Prime40Part00
import Prime40Part01
import Prime40Part02
import Prime40Part03
import Prime40Part04
import Prime40Part05
import Prime40Part06
import Prime40Part07
import Prime40Part08
import Prime40Part09
import Prime40Part10
import Prime40Part11
import Prime40Part12
import Prime40Part13
import Prime40Part14
import Prime40Part15
import Prime40Part16
import Prime40Part17
import Prime40Part18
import Prime40Part19
import Prime40Part20
import Prime40Part21
import Prime40Part22
import Prime40Part23
import Prime40Part24
namespace ButheAnchor.Seven.Extended
private theorem t0_1 : checkRun wideCheck 12 1=true := Prime40Part00.bound
private theorem t1_2 : checkRun wideCheck 12 13=true := Prime40Part01.bound
private theorem t2_3 : checkRun wideCheck 12 25=true := Prime40Part02.bound
private theorem t1_3 : checkRun wideCheck 24 13=true := checkRun_join (p:=wideCheck) (s:=13) (n:=12) (m:=12) t1_2 t2_3
private theorem t0_3 : checkRun wideCheck 36 1=true := checkRun_join (p:=wideCheck) (s:=1) (n:=12) (m:=24) t0_1 t1_3
private theorem t3_4 : checkRun wideCheck 12 37=true := Prime40Part03.bound
private theorem t4_5 : checkRun wideCheck 12 49=true := Prime40Part04.bound
private theorem t5_6 : checkRun wideCheck 12 61=true := Prime40Part05.bound
private theorem t4_6 : checkRun wideCheck 24 49=true := checkRun_join (p:=wideCheck) (s:=49) (n:=12) (m:=12) t4_5 t5_6
private theorem t3_6 : checkRun wideCheck 36 37=true := checkRun_join (p:=wideCheck) (s:=37) (n:=12) (m:=24) t3_4 t4_6
private theorem t0_6 : checkRun wideCheck 72 1=true := checkRun_join (p:=wideCheck) (s:=1) (n:=36) (m:=36) t0_3 t3_6
private theorem t6_7 : checkRun wideCheck 12 73=true := Prime40Part06.bound
private theorem t7_8 : checkRun wideCheck 12 85=true := Prime40Part07.bound
private theorem t8_9 : checkRun wideCheck 12 97=true := Prime40Part08.bound
private theorem t7_9 : checkRun wideCheck 24 85=true := checkRun_join (p:=wideCheck) (s:=85) (n:=12) (m:=12) t7_8 t8_9
private theorem t6_9 : checkRun wideCheck 36 73=true := checkRun_join (p:=wideCheck) (s:=73) (n:=12) (m:=24) t6_7 t7_9
private theorem t9_10 : checkRun wideCheck 12 109=true := Prime40Part09.bound
private theorem t10_11 : checkRun wideCheck 12 121=true := Prime40Part10.bound
private theorem t11_12 : checkRun wideCheck 12 133=true := Prime40Part11.bound
private theorem t10_12 : checkRun wideCheck 24 121=true := checkRun_join (p:=wideCheck) (s:=121) (n:=12) (m:=12) t10_11 t11_12
private theorem t9_12 : checkRun wideCheck 36 109=true := checkRun_join (p:=wideCheck) (s:=109) (n:=12) (m:=24) t9_10 t10_12
private theorem t6_12 : checkRun wideCheck 72 73=true := checkRun_join (p:=wideCheck) (s:=73) (n:=36) (m:=36) t6_9 t9_12
private theorem t0_12 : checkRun wideCheck 144 1=true := checkRun_join (p:=wideCheck) (s:=1) (n:=72) (m:=72) t0_6 t6_12
private theorem t12_13 : checkRun wideCheck 12 145=true := Prime40Part12.bound
private theorem t13_14 : checkRun wideCheck 12 157=true := Prime40Part13.bound
private theorem t14_15 : checkRun wideCheck 12 169=true := Prime40Part14.bound
private theorem t13_15 : checkRun wideCheck 24 157=true := checkRun_join (p:=wideCheck) (s:=157) (n:=12) (m:=12) t13_14 t14_15
private theorem t12_15 : checkRun wideCheck 36 145=true := checkRun_join (p:=wideCheck) (s:=145) (n:=12) (m:=24) t12_13 t13_15
private theorem t15_16 : checkRun wideCheck 12 181=true := Prime40Part15.bound
private theorem t16_17 : checkRun wideCheck 12 193=true := Prime40Part16.bound
private theorem t17_18 : checkRun wideCheck 12 205=true := Prime40Part17.bound
private theorem t16_18 : checkRun wideCheck 24 193=true := checkRun_join (p:=wideCheck) (s:=193) (n:=12) (m:=12) t16_17 t17_18
private theorem t15_18 : checkRun wideCheck 36 181=true := checkRun_join (p:=wideCheck) (s:=181) (n:=12) (m:=24) t15_16 t16_18
private theorem t12_18 : checkRun wideCheck 72 145=true := checkRun_join (p:=wideCheck) (s:=145) (n:=36) (m:=36) t12_15 t15_18
private theorem t18_19 : checkRun wideCheck 12 217=true := Prime40Part18.bound
private theorem t19_20 : checkRun wideCheck 12 229=true := Prime40Part19.bound
private theorem t20_21 : checkRun wideCheck 12 241=true := Prime40Part20.bound
private theorem t19_21 : checkRun wideCheck 24 229=true := checkRun_join (p:=wideCheck) (s:=229) (n:=12) (m:=12) t19_20 t20_21
private theorem t18_21 : checkRun wideCheck 36 217=true := checkRun_join (p:=wideCheck) (s:=217) (n:=12) (m:=24) t18_19 t19_21
private theorem t21_22 : checkRun wideCheck 12 253=true := Prime40Part21.bound
private theorem t22_23 : checkRun wideCheck 12 265=true := Prime40Part22.bound
private theorem t21_23 : checkRun wideCheck 24 253=true := checkRun_join (p:=wideCheck) (s:=253) (n:=12) (m:=12) t21_22 t22_23
private theorem t23_24 : checkRun wideCheck 12 277=true := Prime40Part23.bound
private theorem t24_25 : checkRun wideCheck 6 289=true := Prime40Part24.bound
private theorem t23_25 : checkRun wideCheck 18 277=true := checkRun_join (p:=wideCheck) (s:=277) (n:=12) (m:=6) t23_24 t24_25
private theorem t21_25 : checkRun wideCheck 42 253=true := checkRun_join (p:=wideCheck) (s:=253) (n:=24) (m:=18) t21_23 t23_25
private theorem t18_25 : checkRun wideCheck 78 217=true := checkRun_join (p:=wideCheck) (s:=217) (n:=36) (m:=42) t18_21 t21_25
private theorem t12_25 : checkRun wideCheck 150 145=true := checkRun_join (p:=wideCheck) (s:=145) (n:=72) (m:=78) t12_18 t18_25
private theorem t0_25 : checkRun wideCheck 294 1=true := checkRun_join (p:=wideCheck) (s:=1) (n:=144) (m:=150) t0_12 t12_25
theorem widePrime_sound {p : ℕ} (h : widePrime p=true) : p.Prime :=
  wide_sound (fun b pos hi => checkRun_spec.mp t0_25 b pos (by omega)) h
end ButheAnchor.Seven.Extended
