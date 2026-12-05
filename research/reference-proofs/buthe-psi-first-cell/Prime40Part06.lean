import WidePrimeCheck
namespace ButheAnchor.Seven.Extended.Prime40Part06
private theorem t73_74 : checkRun wideCheck 1 73=true := by decide +kernel
private theorem t74_75 : checkRun wideCheck 1 74=true := by decide +kernel
private theorem t75_76 : checkRun wideCheck 1 75=true := by decide +kernel
private theorem t74_76 : checkRun wideCheck 2 74=true := checkRun_join (p:=wideCheck) (s:=74) (n:=1) (m:=1) t74_75 t75_76
private theorem t73_76 : checkRun wideCheck 3 73=true := checkRun_join (p:=wideCheck) (s:=73) (n:=1) (m:=2) t73_74 t74_76
private theorem t76_77 : checkRun wideCheck 1 76=true := by decide +kernel
private theorem t77_78 : checkRun wideCheck 1 77=true := by decide +kernel
private theorem t78_79 : checkRun wideCheck 1 78=true := by decide +kernel
private theorem t77_79 : checkRun wideCheck 2 77=true := checkRun_join (p:=wideCheck) (s:=77) (n:=1) (m:=1) t77_78 t78_79
private theorem t76_79 : checkRun wideCheck 3 76=true := checkRun_join (p:=wideCheck) (s:=76) (n:=1) (m:=2) t76_77 t77_79
private theorem t73_79 : checkRun wideCheck 6 73=true := checkRun_join (p:=wideCheck) (s:=73) (n:=3) (m:=3) t73_76 t76_79
private theorem t79_80 : checkRun wideCheck 1 79=true := by decide +kernel
private theorem t80_81 : checkRun wideCheck 1 80=true := by decide +kernel
private theorem t81_82 : checkRun wideCheck 1 81=true := by decide +kernel
private theorem t80_82 : checkRun wideCheck 2 80=true := checkRun_join (p:=wideCheck) (s:=80) (n:=1) (m:=1) t80_81 t81_82
private theorem t79_82 : checkRun wideCheck 3 79=true := checkRun_join (p:=wideCheck) (s:=79) (n:=1) (m:=2) t79_80 t80_82
private theorem t82_83 : checkRun wideCheck 1 82=true := by decide +kernel
private theorem t83_84 : checkRun wideCheck 1 83=true := by decide +kernel
private theorem t84_85 : checkRun wideCheck 1 84=true := by decide +kernel
private theorem t83_85 : checkRun wideCheck 2 83=true := checkRun_join (p:=wideCheck) (s:=83) (n:=1) (m:=1) t83_84 t84_85
private theorem t82_85 : checkRun wideCheck 3 82=true := checkRun_join (p:=wideCheck) (s:=82) (n:=1) (m:=2) t82_83 t83_85
private theorem t79_85 : checkRun wideCheck 6 79=true := checkRun_join (p:=wideCheck) (s:=79) (n:=3) (m:=3) t79_82 t82_85
private theorem t73_85 : checkRun wideCheck 12 73=true := checkRun_join (p:=wideCheck) (s:=73) (n:=6) (m:=6) t73_79 t79_85
alias bound := t73_85
end ButheAnchor.Seven.Extended.Prime40Part06
