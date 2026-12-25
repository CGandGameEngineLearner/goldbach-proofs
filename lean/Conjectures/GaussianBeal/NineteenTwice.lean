import Mathlib
import Conjectures.GaussianBeal.NineteenTwice.F00
import Conjectures.GaussianBeal.NineteenTwice.F01
import Conjectures.GaussianBeal.NineteenTwice.F02
import Conjectures.GaussianBeal.NineteenTwice.F03
import Conjectures.GaussianBeal.NineteenTwice.F04
import Conjectures.GaussianBeal.NineteenTwice.F05
import Conjectures.GaussianBeal.NineteenTwice.F06
import Conjectures.GaussianBeal.NineteenTwice.F07
import Conjectures.GaussianBeal.NineteenTwice.F08
import Conjectures.GaussianBeal.NineteenTwice.F09
import Conjectures.GaussianBeal.NineteenTwice.F10
import Conjectures.GaussianBeal.NineteenTwice.F11
import Conjectures.GaussianBeal.NineteenTwice.F12
import Conjectures.GaussianBeal.NineteenTwice.F13
import Conjectures.GaussianBeal.NineteenTwice.F14
import Conjectures.GaussianBeal.NineteenTwice.F15
import Conjectures.GaussianBeal.NineteenTwice.F16
import Conjectures.GaussianBeal.NineteenTwice.F17
import Conjectures.GaussianBeal.NineteenTwice.F18
import Conjectures.GaussianBeal.NineteenTwice.F19
import Conjectures.GaussianBeal.NineteenTwice.F20
import Conjectures.GaussianBeal.NineteenTwice.F21
import Conjectures.GaussianBeal.NineteenTwice.F22
import Conjectures.GaussianBeal.NineteenTwice.F23
import Conjectures.GaussianBeal.NineteenTwice.F24
import Conjectures.GaussianBeal.NineteenTwice.F25
import Conjectures.GaussianBeal.NineteenTwice.F26
import Conjectures.GaussianBeal.NineteenTwice.F27
import Conjectures.GaussianBeal.NineteenTwice.F28
import Conjectures.GaussianBeal.NineteenTwice.F29
import Conjectures.GaussianBeal.NineteenTwice.F30
import Conjectures.GaussianBeal.NineteenTwice.F31
import Conjectures.GaussianBeal.NineteenTwice.F32
import Conjectures.GaussianBeal.NineteenTwice.F33
import Conjectures.GaussianBeal.NineteenTwice.F34
import Conjectures.GaussianBeal.NineteenTwice.F35
import Conjectures.GaussianBeal.NineteenTwice.F36
import Conjectures.GaussianBeal.NineteenTwice.F37
import Conjectures.GaussianBeal.NineteenTwice.F38
import Conjectures.GaussianBeal.NineteenTwice.F39
import Conjectures.GaussianBeal.NineteenTwice.F40
import Conjectures.GaussianBeal.NineteenTwice.F41
import Conjectures.GaussianBeal.NineteenTwice.F42
import Conjectures.GaussianBeal.NineteenTwice.F43
import Conjectures.GaussianBeal.NineteenTwice.F44

open NT NT.Cb in
set_option maxHeartbeats 4000000 in
theorem Conjectures.GaussianBeal.NineteenTwice : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([730, 746, 890, 962, 1018, 1090, 1098, 1250, 1306, 1450, 1458, 1466, 1602, 1682, 1850, 1898, 1954, 1970, 2026, 2098, 2122, 2258, 2314, 2330, 2386, 2458, 2474, 2482, 2554] : List ℕ) →
    N b ≤ 6458926003055623933 →
    a ^ 3 + b ^ 5 ≠ c ^ 19) := by
  intro a b c N _ hB _ _ ha hb hc hs he
  obtain ⟨z,hz,hbad⟩ := NT.reduce c hc ⟨a,b,hB,hs,ha,hb,he⟩
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
