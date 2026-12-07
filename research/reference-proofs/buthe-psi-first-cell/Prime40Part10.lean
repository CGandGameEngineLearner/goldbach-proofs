import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part10
private theorem t121_122 : checkRun wideCheck 1 121=true := by decide +kernel
private theorem t122_123 : checkRun wideCheck 1 122=true := by decide +kernel
private theorem t123_124 : checkRun wideCheck 1 123=true := by decide +kernel
private theorem t122_124 : checkRun wideCheck 2 122=true := checkRun_join (p:=wideCheck) (s:=122) (n:=1) (m:=1) t122_123 t123_124
private theorem t121_124 : checkRun wideCheck 3 121=true := checkRun_join (p:=wideCheck) (s:=121) (n:=1) (m:=2) t121_122 t122_124
private theorem t124_125 : checkRun wideCheck 1 124=true := by decide +kernel
private theorem t125_126 : checkRun wideCheck 1 125=true := by decide +kernel
private theorem t126_127 : checkRun wideCheck 1 126=true := by decide +kernel
private theorem t125_127 : checkRun wideCheck 2 125=true := checkRun_join (p:=wideCheck) (s:=125) (n:=1) (m:=1) t125_126 t126_127
private theorem t124_127 : checkRun wideCheck 3 124=true := checkRun_join (p:=wideCheck) (s:=124) (n:=1) (m:=2) t124_125 t125_127
private theorem t121_127 : checkRun wideCheck 6 121=true := checkRun_join (p:=wideCheck) (s:=121) (n:=3) (m:=3) t121_124 t124_127
private theorem t127_128 : checkRun wideCheck 1 127=true := by decide +kernel
private theorem t128_129 : checkRun wideCheck 1 128=true := by decide +kernel
private theorem t129_130 : checkRun wideCheck 1 129=true := by decide +kernel
private theorem t128_130 : checkRun wideCheck 2 128=true := checkRun_join (p:=wideCheck) (s:=128) (n:=1) (m:=1) t128_129 t129_130
private theorem t127_130 : checkRun wideCheck 3 127=true := checkRun_join (p:=wideCheck) (s:=127) (n:=1) (m:=2) t127_128 t128_130
private theorem t130_131 : checkRun wideCheck 1 130=true := by decide +kernel
private theorem t131_132 : checkRun wideCheck 1 131=true := by decide +kernel
private theorem t132_133 : checkRun wideCheck 1 132=true := by decide +kernel
private theorem t131_133 : checkRun wideCheck 2 131=true := checkRun_join (p:=wideCheck) (s:=131) (n:=1) (m:=1) t131_132 t132_133
private theorem t130_133 : checkRun wideCheck 3 130=true := checkRun_join (p:=wideCheck) (s:=130) (n:=1) (m:=2) t130_131 t131_133
private theorem t127_133 : checkRun wideCheck 6 127=true := checkRun_join (p:=wideCheck) (s:=127) (n:=3) (m:=3) t127_130 t130_133
private theorem t121_133 : checkRun wideCheck 12 121=true := checkRun_join (p:=wideCheck) (s:=121) (n:=6) (m:=6) t121_127 t127_133
alias bound := t121_133
end ButheAnchor.Seven.Extended.Prime40Part10
