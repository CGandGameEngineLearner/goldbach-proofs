import Mathlib
import Conjectures.GaussianBeal.SeventeenFour.F00
import Conjectures.GaussianBeal.SeventeenFour.F01
import Conjectures.GaussianBeal.SeventeenFour.F02
import Conjectures.GaussianBeal.SeventeenFour.F03
import Conjectures.GaussianBeal.SeventeenFour.F04
import Conjectures.GaussianBeal.SeventeenFour.F05
import Conjectures.GaussianBeal.SeventeenFour.F06
import Conjectures.GaussianBeal.SeventeenFour.F07
import Conjectures.GaussianBeal.SeventeenFour.F08
import Conjectures.GaussianBeal.SeventeenFour.F09
import Conjectures.GaussianBeal.SeventeenFour.F10
import Conjectures.GaussianBeal.SeventeenFour.F11
import Conjectures.GaussianBeal.SeventeenFour.F12
import Conjectures.GaussianBeal.SeventeenFour.F13
import Conjectures.GaussianBeal.SeventeenFour.F14
import Conjectures.GaussianBeal.SeventeenFour.F15
import Conjectures.GaussianBeal.SeventeenFour.F16
import Conjectures.GaussianBeal.SeventeenFour.F17
import Conjectures.GaussianBeal.SeventeenFour.F18
import Conjectures.GaussianBeal.SeventeenFour.F19
import Conjectures.GaussianBeal.SeventeenFour.F20
import Conjectures.GaussianBeal.SeventeenFour.F21
import Conjectures.GaussianBeal.SeventeenFour.F22
import Conjectures.GaussianBeal.SeventeenFour.F23
import Conjectures.GaussianBeal.SeventeenFour.F24
import Conjectures.GaussianBeal.SeventeenFour.F25
import Conjectures.GaussianBeal.SeventeenFour.F26
import Conjectures.GaussianBeal.SeventeenFour.F27
import Conjectures.GaussianBeal.SeventeenFour.F28
import Conjectures.GaussianBeal.SeventeenFour.F29
import Conjectures.GaussianBeal.SeventeenFour.F30
import Conjectures.GaussianBeal.SeventeenFour.F31
import Conjectures.GaussianBeal.SeventeenFour.F32
import Conjectures.GaussianBeal.SeventeenFour.F33
import Conjectures.GaussianBeal.SeventeenFour.F34
import Conjectures.GaussianBeal.SeventeenFour.F35
import Conjectures.GaussianBeal.SeventeenFour.F36
import Conjectures.GaussianBeal.SeventeenFour.F37
import Conjectures.GaussianBeal.SeventeenFour.F38
import Conjectures.GaussianBeal.SeventeenFour.F39
import Conjectures.GaussianBeal.SeventeenFour.F40
import Conjectures.GaussianBeal.SeventeenFour.F41
import Conjectures.GaussianBeal.SeventeenFour.F42
import Conjectures.GaussianBeal.SeventeenFour.F43
import Conjectures.GaussianBeal.SeventeenFour.F44
import Conjectures.GaussianBeal.SeventeenFour.F45
import Conjectures.GaussianBeal.SeventeenFour.F46
import Conjectures.GaussianBeal.SeventeenFour.F47
import Conjectures.GaussianBeal.SeventeenFour.F48
import Conjectures.GaussianBeal.SeventeenFour.F49
import Conjectures.GaussianBeal.SeventeenFour.F50
import Conjectures.GaussianBeal.SeventeenFour.F51
import Conjectures.GaussianBeal.SeventeenFour.F52
import Conjectures.GaussianBeal.SeventeenFour.F53
import Conjectures.GaussianBeal.SeventeenFour.F54
import Conjectures.GaussianBeal.SeventeenFour.F55
import Conjectures.GaussianBeal.SeventeenFour.F56
import Conjectures.GaussianBeal.SeventeenFour.F57
import Conjectures.GaussianBeal.SeventeenFour.F58
import Conjectures.GaussianBeal.SeventeenFour.F59
import Conjectures.GaussianBeal.SeventeenFour.F60
import Conjectures.GaussianBeal.SeventeenFour.F61
import Conjectures.GaussianBeal.SeventeenFour.F62
import Conjectures.GaussianBeal.SeventeenFour.F63
import Conjectures.GaussianBeal.SeventeenFour.F64
import Conjectures.GaussianBeal.SeventeenFour.F65
import Conjectures.GaussianBeal.SeventeenFour.F66
import Conjectures.GaussianBeal.SeventeenFour.F67
import Conjectures.GaussianBeal.SeventeenFour.F68
import Conjectures.GaussianBeal.SeventeenFour.F69
import Conjectures.GaussianBeal.SeventeenFour.F70
import Conjectures.GaussianBeal.SeventeenFour.F71
import Conjectures.GaussianBeal.SeventeenFour.F72
import Conjectures.GaussianBeal.SeventeenFour.F73
import Conjectures.GaussianBeal.SeventeenFour.F74
import Conjectures.GaussianBeal.SeventeenFour.F75
import Conjectures.GaussianBeal.SeventeenFour.F76
import Conjectures.GaussianBeal.SeventeenFour.F77
import Conjectures.GaussianBeal.SeventeenFour.F78
import Conjectures.GaussianBeal.SeventeenFour.F79
import Conjectures.GaussianBeal.SeventeenFour.F80
import Conjectures.GaussianBeal.SeventeenFour.F81
import Conjectures.GaussianBeal.SeventeenFour.F82
import Conjectures.GaussianBeal.SeventeenFour.F83
import Conjectures.GaussianBeal.SeventeenFour.F84
import Conjectures.GaussianBeal.SeventeenFour.F85

open SF SF.Cb in
set_option maxHeartbeats 4000000 in
theorem Conjectures.GaussianBeal.SeventeenFour : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([720, 776, 784, 800, 808, 820, 832, 848, 872, 900, 904, 928, 936, 968, 976, 1000, 1040, 1088, 1096, 1108, 1152, 1160, 1168, 1172, 1184, 1192, 1224, 1256, 1280, 1300, 1312, 1332, 1352, 1360, 1384, 1396, 1412, 1424, 1440, 1448, 1480, 1544, 1552, 1556, 1568, 1576, 1600, 1616, 1640, 1664, 1696, 1700, 1732, 1744, 1768, 1780, 1808, 1832, 1844, 1856, 1864, 1928, 1936, 1952, 1960, 1972, 2056, 2080] : List ℕ) →
    N b ≤ 3366101259563687 →
    a ^ 3 + b ^ 5 ≠ c ^ 17) := by
  intro a b c N _ hB _ _ ha hb hc hs he
  obtain ⟨z,hz,hbad⟩ := SF.reduce c hc ⟨a,b,hB,hs,ha,hb,he⟩
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact done0 hbad
  · exact done1 hbad
  · exact done2 hbad
  · exact done3 hbad
  · exact done4 hbad
  · exact done5 hbad
  · exact done6 hbad
  · exact done7 hbad
  · exact done8 hbad
  · exact done9 hbad
  · exact done10 hbad
  · exact done11 hbad
  · exact done12 hbad
  · exact done13 hbad
  · exact done14 hbad
  · exact done15 hbad
  · exact done16 hbad
  · exact done17 hbad
  · exact done18 hbad
  · exact done19 hbad
  · exact done20 hbad
  · exact done21 hbad
  · exact done22 hbad
  · exact done23 hbad
  · exact done24 hbad
  · exact done25 hbad
  · exact done26 hbad
  · exact done27 hbad
  · exact done28 hbad
  · exact done29 hbad
  · exact done30 hbad
  · exact done31 hbad
  · exact done32 hbad
  · exact done33 hbad
  · exact done34 hbad
  · exact done35 hbad
  · exact done36 hbad
  · exact done37 hbad
  · exact done38 hbad
  · exact done39 hbad
  · exact done40 hbad
  · exact done41 hbad
  · exact done42 hbad
  · exact done43 hbad
  · exact done44 hbad
  · exact done45 hbad
  · exact done46 hbad
  · exact done47 hbad
  · exact done48 hbad
  · exact done49 hbad
  · exact done50 hbad
  · exact done51 hbad
  · exact done52 hbad
  · exact done53 hbad
  · exact done54 hbad
  · exact done55 hbad
  · exact done56 hbad
  · exact done57 hbad
  · exact done58 hbad
  · exact done59 hbad
  · exact done60 hbad
  · exact done61 hbad
  · exact done62 hbad
  · exact done63 hbad
  · exact done64 hbad
  · exact done65 hbad
  · exact done66 hbad
  · exact done67 hbad
  · exact done68 hbad
  · exact done69 hbad
  · exact done70 hbad
  · exact done71 hbad
  · exact done72 hbad
  · exact done73 hbad
  · exact done74 hbad
  · exact done75 hbad
  · exact done76 hbad
  · exact done77 hbad
  · exact done78 hbad
  · exact done79 hbad
  · exact done80 hbad
  · exact done81 hbad
  · exact done82 hbad
  · exact done83 hbad
  · exact done84 hbad
  · exact done85 hbad
  · exact done86 hbad
