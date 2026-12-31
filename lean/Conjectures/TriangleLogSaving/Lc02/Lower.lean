import Conjectures.TriangleLogSaving.Lc02.Combined
import Conjectures.TriangleLogSaving.Lc02.Pieces

namespace LC02

theorem lower : ∃ S T, valid 12 S T :=
  combined ⟨@sub,@gc,@hc,@equal_reads⟩
    L_0_ok R_0_ok F_0_ok
    L_1_ok R_1_ok F_1_ok
    L_2_ok R_2_ok F_2_ok
    L_3_ok R_3_ok F_3_ok
    L_4_ok R_4_ok F_4_ok
    L_5_ok R_5_ok F_5_ok
    L_6_ok R_6_ok F_6_ok
    L_7_ok R_7_ok F_7_ok
    L_8_ok R_8_ok F_8_ok
    L_9_ok R_9_ok F_9_ok
    L_10_ok R_10_ok F_10_ok
    L_11_ok R_11_ok F_11_ok

end LC02
