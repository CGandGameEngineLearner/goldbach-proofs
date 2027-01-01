import Conjectures.TriangleLogSaving.Hj06.Q00
import Conjectures.TriangleLogSaving.Hj06.Q01
import Conjectures.TriangleLogSaving.Hj06.Q02
import Conjectures.TriangleLogSaving.Hj06.Q03
import Conjectures.TriangleLogSaving.Hj06.Q04
import Conjectures.TriangleLogSaving.Hj06.Q05
import Conjectures.TriangleLogSaving.Hj06.Q06
import Conjectures.TriangleLogSaving.Hj06.Q07
import Conjectures.TriangleLogSaving.Hj06.Q08
import Conjectures.TriangleLogSaving.Hj06.Q09
import Conjectures.TriangleLogSaving.Hj06.Q10
import Conjectures.TriangleLogSaving.Hj06.Q11
import Conjectures.TriangleLogSaving.Hj06.Q12
import Conjectures.TriangleLogSaving.Hj06.Q13
import Conjectures.TriangleLogSaving.Hj06.Q14
import Conjectures.TriangleLogSaving.Hj06.Q15
import Conjectures.TriangleLogSaving.Hj06.Q16
import Conjectures.TriangleLogSaving.Hj06.Q17
import Conjectures.TriangleLogSaving.Hj06.Q18
import Conjectures.TriangleLogSaving.Hj06.Q19
import Conjectures.TriangleLogSaving.Hj06.Q20
import Conjectures.TriangleLogSaving.Hj06.Q21
import Conjectures.TriangleLogSaving.Hj06.Q22
import Conjectures.TriangleLogSaving.Hj06.Q23
import Conjectures.TriangleLogSaving.Hj06.Q24
import Conjectures.TriangleLogSaving.Hj06.Q25
import Conjectures.TriangleLogSaving.Hj06.Q26
import Conjectures.TriangleLogSaving.Hj06.Q27
import Conjectures.TriangleLogSaving.Hj06.Q28
import Conjectures.TriangleLogSaving.Hj06.Q29
import Conjectures.TriangleLogSaving.Hj06.Q30
import Conjectures.TriangleLogSaving.Hj06.Q31
import Conjectures.TriangleLogSaving.Hj06.Q32
import Conjectures.TriangleLogSaving.Hj06.Q33
import Conjectures.TriangleLogSaving.Hj06.Q34
import Conjectures.TriangleLogSaving.Hj06.Q35
import Conjectures.TriangleLogSaving.Hj06.Q36
import Conjectures.TriangleLogSaving.Hj06.Q37
import Conjectures.TriangleLogSaving.Hj06.Q38
import Conjectures.TriangleLogSaving.Hj06.Q39
import Conjectures.TriangleLogSaving.Hj06.Q40
import Conjectures.TriangleLogSaving.Hj06.Q41
import Conjectures.TriangleLogSaving.Hj06.Q42
import Conjectures.TriangleLogSaving.Hj06.Q43
import Conjectures.TriangleLogSaving.Hj06.Q44
import Conjectures.TriangleLogSaving.Hj06.Q45
import Conjectures.TriangleLogSaving.Hj06.Q46
import Conjectures.TriangleLogSaving.Hj06.Q47

namespace H6

def pages : ℕ → ℕ := (branch 96 (branch 48 (branch 24 (branch 12 (branch 4 Q00.sheet (branch 8 Q01.sheet Q02.sheet)) (branch 16 Q03.sheet (branch 20 Q04.sheet Q05.sheet))) (branch 36 (branch 28 Q06.sheet (branch 32 Q07.sheet Q08.sheet)) (branch 40 Q09.sheet (branch 44 Q10.sheet Q11.sheet)))) (branch 72 (branch 60 (branch 52 Q12.sheet (branch 56 Q13.sheet Q14.sheet)) (branch 64 Q15.sheet (branch 68 Q16.sheet Q17.sheet))) (branch 84 (branch 76 Q18.sheet (branch 80 Q19.sheet Q20.sheet)) (branch 88 Q21.sheet (branch 92 Q22.sheet Q23.sheet))))) (branch 144 (branch 120 (branch 108 (branch 100 Q24.sheet (branch 104 Q25.sheet Q26.sheet)) (branch 112 Q27.sheet (branch 116 Q28.sheet Q29.sheet))) (branch 132 (branch 124 Q30.sheet (branch 128 Q31.sheet Q32.sheet)) (branch 136 Q33.sheet (branch 140 Q34.sheet Q35.sheet)))) (branch 168 (branch 156 (branch 148 Q36.sheet (branch 152 Q37.sheet Q38.sheet)) (branch 160 Q39.sheet (branch 164 Q40.sheet Q41.sheet))) (branch 180 (branch 172 Q42.sheet (branch 176 Q43.sheet Q44.sheet)) (branch 184 Q45.sheet (branch 188 Q46.sheet Q47.sheet))))))
theorem pages_ok : covers 0 192 pages :=
  (glue (glue (glue (glue (glue Q00.ok (glue Q01.ok Q02.ok)) (glue Q03.ok (glue Q04.ok Q05.ok))) (glue (glue Q06.ok (glue Q07.ok Q08.ok)) (glue Q09.ok (glue Q10.ok Q11.ok)))) (glue (glue (glue Q12.ok (glue Q13.ok Q14.ok)) (glue Q15.ok (glue Q16.ok Q17.ok))) (glue (glue Q18.ok (glue Q19.ok Q20.ok)) (glue Q21.ok (glue Q22.ok Q23.ok))))) (glue (glue (glue (glue Q24.ok (glue Q25.ok Q26.ok)) (glue Q27.ok (glue Q28.ok Q29.ok))) (glue (glue Q30.ok (glue Q31.ok Q32.ok)) (glue Q33.ok (glue Q34.ok Q35.ok)))) (glue (glue (glue Q36.ok (glue Q37.ok Q38.ok)) (glue Q39.ok (glue Q40.ok Q41.ok))) (glue (glue Q42.ok (glue Q43.ok Q44.ok)) (glue Q45.ok (glue Q46.ok Q47.ok))))))

end H6
