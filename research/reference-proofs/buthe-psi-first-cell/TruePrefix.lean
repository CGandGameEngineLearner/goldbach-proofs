import TrueMu
import PrefixPart00
import PrefixPart01
import PrefixPart02
import PrefixPart03
import PrefixPart04
import PrefixPart05
import PrefixPart06
import PrefixPart07
import PrefixPart08
import PrefixPart09
import PrefixPart10
import PrefixPart11
import PrefixPart12
import PrefixPart13
import PrefixPart14
import PrefixPart15
namespace ButheAnchor.Seven
private theorem t0_1 : checkRun (blockTest smallWord) 256 0=true := PrefixPart00.bound
private theorem t1_2 : checkRun (blockTest smallWord) 256 256=true := PrefixPart01.bound
private theorem t0_2 : checkRun (blockTest smallWord) 512 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=256) (m:=256) t0_1 t1_2
private theorem t2_3 : checkRun (blockTest smallWord) 256 512=true := PrefixPart02.bound
private theorem t3_4 : checkRun (blockTest smallWord) 256 768=true := PrefixPart03.bound
private theorem t2_4 : checkRun (blockTest smallWord) 512 512=true := checkRun_join (p:=blockTest smallWord) (s:=512) (n:=256) (m:=256) t2_3 t3_4
private theorem t0_4 : checkRun (blockTest smallWord) 1024 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=512) (m:=512) t0_2 t2_4
private theorem t4_5 : checkRun (blockTest smallWord) 256 1024=true := PrefixPart04.bound
private theorem t5_6 : checkRun (blockTest smallWord) 256 1280=true := PrefixPart05.bound
private theorem t4_6 : checkRun (blockTest smallWord) 512 1024=true := checkRun_join (p:=blockTest smallWord) (s:=1024) (n:=256) (m:=256) t4_5 t5_6
private theorem t6_7 : checkRun (blockTest smallWord) 256 1536=true := PrefixPart06.bound
private theorem t7_8 : checkRun (blockTest smallWord) 256 1792=true := PrefixPart07.bound
private theorem t6_8 : checkRun (blockTest smallWord) 512 1536=true := checkRun_join (p:=blockTest smallWord) (s:=1536) (n:=256) (m:=256) t6_7 t7_8
private theorem t4_8 : checkRun (blockTest smallWord) 1024 1024=true := checkRun_join (p:=blockTest smallWord) (s:=1024) (n:=512) (m:=512) t4_6 t6_8
private theorem t0_8 : checkRun (blockTest smallWord) 2048 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=1024) (m:=1024) t0_4 t4_8
private theorem t8_9 : checkRun (blockTest smallWord) 256 2048=true := PrefixPart08.bound
private theorem t9_10 : checkRun (blockTest smallWord) 256 2304=true := PrefixPart09.bound
private theorem t8_10 : checkRun (blockTest smallWord) 512 2048=true := checkRun_join (p:=blockTest smallWord) (s:=2048) (n:=256) (m:=256) t8_9 t9_10
private theorem t10_11 : checkRun (blockTest smallWord) 256 2560=true := PrefixPart10.bound
private theorem t11_12 : checkRun (blockTest smallWord) 256 2816=true := PrefixPart11.bound
private theorem t10_12 : checkRun (blockTest smallWord) 512 2560=true := checkRun_join (p:=blockTest smallWord) (s:=2560) (n:=256) (m:=256) t10_11 t11_12
private theorem t8_12 : checkRun (blockTest smallWord) 1024 2048=true := checkRun_join (p:=blockTest smallWord) (s:=2048) (n:=512) (m:=512) t8_10 t10_12
private theorem t12_13 : checkRun (blockTest smallWord) 256 3072=true := PrefixPart12.bound
private theorem t13_14 : checkRun (blockTest smallWord) 256 3328=true := PrefixPart13.bound
private theorem t12_14 : checkRun (blockTest smallWord) 512 3072=true := checkRun_join (p:=blockTest smallWord) (s:=3072) (n:=256) (m:=256) t12_13 t13_14
private theorem t14_15 : checkRun (blockTest smallWord) 256 3584=true := PrefixPart14.bound
private theorem t15_16 : checkRun (blockTest smallWord) 67 3840=true := PrefixPart15.bound
private theorem t14_16 : checkRun (blockTest smallWord) 323 3584=true := checkRun_join (p:=blockTest smallWord) (s:=3584) (n:=256) (m:=67) t14_15 t15_16
private theorem t12_16 : checkRun (blockTest smallWord) 835 3072=true := checkRun_join (p:=blockTest smallWord) (s:=3072) (n:=512) (m:=323) t12_14 t14_16
private theorem t8_16 : checkRun (blockTest smallWord) 1859 2048=true := checkRun_join (p:=blockTest smallWord) (s:=2048) (n:=1024) (m:=835) t8_12 t12_16
private theorem t0_16 : checkRun (blockTest smallWord) 3907 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=2048) (m:=1859) t0_8 t8_16
theorem smallValue_correct {n : ℕ} (h : n≤1000000) : smallValue n=ButheAnchor.mertens n :=
  prefix_sound (fun b hb => checkRun_spec.mp t0_16 b (Nat.zero_le b) hb) muValue_correct h
end ButheAnchor.Seven
