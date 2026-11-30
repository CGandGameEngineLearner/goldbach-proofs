import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part07
private theorem t85_86 : checkRun wideCheck 1 85=true := by decide +kernel
private theorem t86_87 : checkRun wideCheck 1 86=true := by decide +kernel
private theorem t87_88 : checkRun wideCheck 1 87=true := by decide +kernel
private theorem t86_88 : checkRun wideCheck 2 86=true := checkRun_join (p:=wideCheck) (s:=86) (n:=1) (m:=1) t86_87 t87_88
private theorem t85_88 : checkRun wideCheck 3 85=true := checkRun_join (p:=wideCheck) (s:=85) (n:=1) (m:=2) t85_86 t86_88
private theorem t88_89 : checkRun wideCheck 1 88=true := by decide +kernel
private theorem t89_90 : checkRun wideCheck 1 89=true := by decide +kernel
private theorem t90_91 : checkRun wideCheck 1 90=true := by decide +kernel
private theorem t89_91 : checkRun wideCheck 2 89=true := checkRun_join (p:=wideCheck) (s:=89) (n:=1) (m:=1) t89_90 t90_91
private theorem t88_91 : checkRun wideCheck 3 88=true := checkRun_join (p:=wideCheck) (s:=88) (n:=1) (m:=2) t88_89 t89_91
private theorem t85_91 : checkRun wideCheck 6 85=true := checkRun_join (p:=wideCheck) (s:=85) (n:=3) (m:=3) t85_88 t88_91
private theorem t91_92 : checkRun wideCheck 1 91=true := by decide +kernel
private theorem t92_93 : checkRun wideCheck 1 92=true := by decide +kernel
private theorem t93_94 : checkRun wideCheck 1 93=true := by decide +kernel
private theorem t92_94 : checkRun wideCheck 2 92=true := checkRun_join (p:=wideCheck) (s:=92) (n:=1) (m:=1) t92_93 t93_94
private theorem t91_94 : checkRun wideCheck 3 91=true := checkRun_join (p:=wideCheck) (s:=91) (n:=1) (m:=2) t91_92 t92_94
private theorem t94_95 : checkRun wideCheck 1 94=true := by decide +kernel
private theorem t95_96 : checkRun wideCheck 1 95=true := by decide +kernel
private theorem t96_97 : checkRun wideCheck 1 96=true := by decide +kernel
private theorem t95_97 : checkRun wideCheck 2 95=true := checkRun_join (p:=wideCheck) (s:=95) (n:=1) (m:=1) t95_96 t96_97
private theorem t94_97 : checkRun wideCheck 3 94=true := checkRun_join (p:=wideCheck) (s:=94) (n:=1) (m:=2) t94_95 t95_97
private theorem t91_97 : checkRun wideCheck 6 91=true := checkRun_join (p:=wideCheck) (s:=91) (n:=3) (m:=3) t91_94 t94_97
private theorem t85_97 : checkRun wideCheck 12 85=true := checkRun_join (p:=wideCheck) (s:=85) (n:=6) (m:=6) t85_91 t91_97
alias bound := t85_97
end ButheAnchor.Seven.Extended.Prime40Part07
