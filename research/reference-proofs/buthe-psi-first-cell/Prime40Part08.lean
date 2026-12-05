import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part08
private theorem t97_98 : checkRun wideCheck 1 97=true := by decide +kernel
private theorem t98_99 : checkRun wideCheck 1 98=true := by decide +kernel
private theorem t99_100 : checkRun wideCheck 1 99=true := by decide +kernel
private theorem t98_100 : checkRun wideCheck 2 98=true := checkRun_join (p:=wideCheck) (s:=98) (n:=1) (m:=1) t98_99 t99_100
private theorem t97_100 : checkRun wideCheck 3 97=true := checkRun_join (p:=wideCheck) (s:=97) (n:=1) (m:=2) t97_98 t98_100
private theorem t100_101 : checkRun wideCheck 1 100=true := by decide +kernel
private theorem t101_102 : checkRun wideCheck 1 101=true := by decide +kernel
private theorem t102_103 : checkRun wideCheck 1 102=true := by decide +kernel
private theorem t101_103 : checkRun wideCheck 2 101=true := checkRun_join (p:=wideCheck) (s:=101) (n:=1) (m:=1) t101_102 t102_103
private theorem t100_103 : checkRun wideCheck 3 100=true := checkRun_join (p:=wideCheck) (s:=100) (n:=1) (m:=2) t100_101 t101_103
private theorem t97_103 : checkRun wideCheck 6 97=true := checkRun_join (p:=wideCheck) (s:=97) (n:=3) (m:=3) t97_100 t100_103
private theorem t103_104 : checkRun wideCheck 1 103=true := by decide +kernel
private theorem t104_105 : checkRun wideCheck 1 104=true := by decide +kernel
private theorem t105_106 : checkRun wideCheck 1 105=true := by decide +kernel
private theorem t104_106 : checkRun wideCheck 2 104=true := checkRun_join (p:=wideCheck) (s:=104) (n:=1) (m:=1) t104_105 t105_106
private theorem t103_106 : checkRun wideCheck 3 103=true := checkRun_join (p:=wideCheck) (s:=103) (n:=1) (m:=2) t103_104 t104_106
private theorem t106_107 : checkRun wideCheck 1 106=true := by decide +kernel
private theorem t107_108 : checkRun wideCheck 1 107=true := by decide +kernel
private theorem t108_109 : checkRun wideCheck 1 108=true := by decide +kernel
private theorem t107_109 : checkRun wideCheck 2 107=true := checkRun_join (p:=wideCheck) (s:=107) (n:=1) (m:=1) t107_108 t108_109
private theorem t106_109 : checkRun wideCheck 3 106=true := checkRun_join (p:=wideCheck) (s:=106) (n:=1) (m:=2) t106_107 t107_109
private theorem t103_109 : checkRun wideCheck 6 103=true := checkRun_join (p:=wideCheck) (s:=103) (n:=3) (m:=3) t103_106 t106_109
private theorem t97_109 : checkRun wideCheck 12 97=true := checkRun_join (p:=wideCheck) (s:=97) (n:=6) (m:=6) t97_103 t103_109
alias bound := t97_109
end ButheAnchor.Seven.Extended.Prime40Part08
