import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part09
private theorem t109_110 : checkRun wideCheck 1 109=true := by decide +kernel
private theorem t110_111 : checkRun wideCheck 1 110=true := by decide +kernel
private theorem t111_112 : checkRun wideCheck 1 111=true := by decide +kernel
private theorem t110_112 : checkRun wideCheck 2 110=true := checkRun_join (p:=wideCheck) (s:=110) (n:=1) (m:=1) t110_111 t111_112
private theorem t109_112 : checkRun wideCheck 3 109=true := checkRun_join (p:=wideCheck) (s:=109) (n:=1) (m:=2) t109_110 t110_112
private theorem t112_113 : checkRun wideCheck 1 112=true := by decide +kernel
private theorem t113_114 : checkRun wideCheck 1 113=true := by decide +kernel
private theorem t114_115 : checkRun wideCheck 1 114=true := by decide +kernel
private theorem t113_115 : checkRun wideCheck 2 113=true := checkRun_join (p:=wideCheck) (s:=113) (n:=1) (m:=1) t113_114 t114_115
private theorem t112_115 : checkRun wideCheck 3 112=true := checkRun_join (p:=wideCheck) (s:=112) (n:=1) (m:=2) t112_113 t113_115
private theorem t109_115 : checkRun wideCheck 6 109=true := checkRun_join (p:=wideCheck) (s:=109) (n:=3) (m:=3) t109_112 t112_115
private theorem t115_116 : checkRun wideCheck 1 115=true := by decide +kernel
private theorem t116_117 : checkRun wideCheck 1 116=true := by decide +kernel
private theorem t117_118 : checkRun wideCheck 1 117=true := by decide +kernel
private theorem t116_118 : checkRun wideCheck 2 116=true := checkRun_join (p:=wideCheck) (s:=116) (n:=1) (m:=1) t116_117 t117_118
private theorem t115_118 : checkRun wideCheck 3 115=true := checkRun_join (p:=wideCheck) (s:=115) (n:=1) (m:=2) t115_116 t116_118
private theorem t118_119 : checkRun wideCheck 1 118=true := by decide +kernel
private theorem t119_120 : checkRun wideCheck 1 119=true := by decide +kernel
private theorem t120_121 : checkRun wideCheck 1 120=true := by decide +kernel
private theorem t119_121 : checkRun wideCheck 2 119=true := checkRun_join (p:=wideCheck) (s:=119) (n:=1) (m:=1) t119_120 t120_121
private theorem t118_121 : checkRun wideCheck 3 118=true := checkRun_join (p:=wideCheck) (s:=118) (n:=1) (m:=2) t118_119 t119_121
private theorem t115_121 : checkRun wideCheck 6 115=true := checkRun_join (p:=wideCheck) (s:=115) (n:=3) (m:=3) t115_118 t118_121
private theorem t109_121 : checkRun wideCheck 12 109=true := checkRun_join (p:=wideCheck) (s:=109) (n:=6) (m:=6) t109_115 t115_121
alias bound := t109_121
end ButheAnchor.Seven.Extended.Prime40Part09
