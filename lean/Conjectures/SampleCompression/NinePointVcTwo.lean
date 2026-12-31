import Mathlib
import Conjectures.SampleCompression.NinePointVcTwo.Classify5
import Conjectures.SampleCompression.NinePointVcTwo.Classify4
import Conjectures.SampleCompression.NinePointVcTwo.Data0
import Conjectures.SampleCompression.NinePointVcTwo.Data1
import Conjectures.SampleCompression.NinePointVcTwo.Data2
import Conjectures.SampleCompression.NinePointVcTwo.Data3
import Conjectures.SampleCompression.NinePointVcTwo.Data4
import Conjectures.SampleCompression.NinePointVcTwo.Data5
import Conjectures.SampleCompression.NinePointVcTwo.Data6
import Conjectures.SampleCompression.NinePointVcTwo.Data7
import Conjectures.SampleCompression.NinePointVcTwo.Data8
import Conjectures.SampleCompression.NinePointVcTwo.Data9
import Conjectures.SampleCompression.NinePointVcTwo.Data10
import Conjectures.SampleCompression.NinePointVcTwo.Data11
import Conjectures.SampleCompression.NinePointVcTwo.Data12
import Conjectures.SampleCompression.NinePointVcTwo.Data13
import Conjectures.SampleCompression.NinePointVcTwo.Data14
import Conjectures.SampleCompression.NinePointVcTwo.Data15
import Conjectures.SampleCompression.NinePointVcTwo.Data16
import Conjectures.SampleCompression.NinePointVcTwo.Data17
import Conjectures.SampleCompression.NinePointVcTwo.Data18
import Conjectures.SampleCompression.NinePointVcTwo.Data19
import Conjectures.SampleCompression.NinePointVcTwo.Data20
import Conjectures.SampleCompression.NinePointVcTwo.Data21
import Conjectures.SampleCompression.NinePointVcTwo.Data22
import Conjectures.SampleCompression.NinePointVcTwo.Data23
import Conjectures.SampleCompression.NinePointVcTwo.Data24
import Conjectures.SampleCompression.NinePointVcTwo.Data25
import Conjectures.SampleCompression.NinePointVcTwo.Data26
import Conjectures.SampleCompression.NinePointVcTwo.Data27
import Conjectures.SampleCompression.NinePointVcTwo.Data28
import Conjectures.SampleCompression.NinePointVcTwo.Data29
import Conjectures.SampleCompression.NinePointVcTwo.Data30
import Conjectures.SampleCompression.NinePointVcTwo.Data31
import Conjectures.SampleCompression.NinePointVcTwo.Data32
import Conjectures.SampleCompression.NinePointVcTwo.Data33
import Conjectures.SampleCompression.NinePointVcTwo.Data34x0
import Conjectures.SampleCompression.NinePointVcTwo.Data34x1
import Conjectures.SampleCompression.NinePointVcTwo.Data34x2
import Conjectures.SampleCompression.NinePointVcTwo.Data34x3
import Conjectures.SampleCompression.NinePointVcTwo.Data34x4
import Conjectures.SampleCompression.NinePointVcTwo.Data35
import Conjectures.SampleCompression.NinePointVcTwo.Data36
import Conjectures.SampleCompression.NinePointVcTwo.Data37
import Conjectures.SampleCompression.NinePointVcTwo.Data38
import Conjectures.SampleCompression.NinePointVcTwo.Data39
import Conjectures.SampleCompression.NinePointVcTwo.Data40
import Conjectures.SampleCompression.NinePointVcTwo.Data41
import Conjectures.SampleCompression.NinePointVcTwo.Data42
import Conjectures.SampleCompression.NinePointVcTwo.Data43
import Conjectures.SampleCompression.NinePointVcTwo.Data44
import Conjectures.SampleCompression.NinePointVcTwo.Data45
import Conjectures.SampleCompression.NinePointVcTwo.Data46
import Conjectures.SampleCompression.NinePointVcTwo.Data47
import Conjectures.SampleCompression.NinePointVcTwo.Data48
import Conjectures.SampleCompression.NinePointVcTwo.Data49
import Conjectures.SampleCompression.NinePointVcTwo.Data50
import Conjectures.SampleCompression.NinePointVcTwo.Data51
import Conjectures.SampleCompression.NinePointVcTwo.Data52
import Conjectures.SampleCompression.NinePointVcTwo.Data53
import Conjectures.SampleCompression.NinePointVcTwo.Data54
import Conjectures.SampleCompression.NinePointVcTwo.Data55
import Conjectures.SampleCompression.NinePointVcTwo.Data56
import Conjectures.SampleCompression.NinePointVcTwo.Data57
import Conjectures.SampleCompression.NinePointVcTwo.Data58
import Conjectures.SampleCompression.NinePointVcTwo.Data59
import Conjectures.SampleCompression.NinePointVcTwo.Data60
import Conjectures.SampleCompression.NinePointVcTwo.Data61
import Conjectures.SampleCompression.NinePointVcTwo.Data62
import Conjectures.SampleCompression.NinePointVcTwo.Data63
import Conjectures.SampleCompression.NinePointVcTwo.Data64
import Conjectures.SampleCompression.NinePointVcTwo.Data65
import Conjectures.SampleCompression.NinePointVcTwo.Data66
import Conjectures.SampleCompression.NinePointVcTwo.Data67
import Conjectures.SampleCompression.NinePointVcTwo.Data68
import Conjectures.SampleCompression.NinePointVcTwo.Data69
import Conjectures.SampleCompression.NinePointVcTwo.Data70
import Conjectures.SampleCompression.NinePointVcTwo.Data71

namespace NineVC

def Menu (a : ℕ) : Prop := ∀ b ∈ ends4, Solved (tile a b 16)

theorem high_period : ∀ b ∈ ends4, ∀ v : Fin 32,
    b.testBit v.val = b.testBit (v.val % 16) := by decide +kernel

theorem all_rows (s : Bool) (h : X → Bool) :
    (4294967295 : ℕ).testBit (view s h) = true := by
  have z : ∀ u : Fin 32, (4294967295 : ℕ).testBit u.val = true := by decide +kernel
  exact z ⟨view s h,block_lt _⟩

theorem reduce (r5 : Node false ends5 0xffffffff) (r4 : Node true ends4 0xffffffff)
    (menus : ∀ a ∈ ends5, Menu a) (H : Set (X → Bool)) (hv : VC H) :
    Comp H 2 := by
  refine r5 0 ?_ H hv (by simp) (fun h _ => all_rows false h)
  intro a ha F hF _ hlo
  refine r4 a ?_ F hF (fun _ => hlo) (fun h _ => all_rows true h)
  intro b hb G hG low high
  apply menus a ha b hb G hG
  intro h hh
  rw [views]
  have z := high_period b hb ⟨view true h,block_lt _⟩
  have hh' : b.testBit (view true h % 16) = true := z.symm.trans (high h hh)
  exact tile_has (low rfl h hh) hh' 16 (Nat.mod_lt _ (by decide))

theorem menu0 : Menu 0xac20fee8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p0b0
  · exact p0b1
  · exact p0b2
  · exact p0b3
  · exact p0b4

theorem menu1 : Menu 0xfbd8d840 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p1b0
  · exact p1b1
  · exact p1b2
  · exact p1b3
  · exact p1b4

theorem menu2 : Menu 0xd840fee8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p2b0
  · exact p2b1
  · exact p2b2
  · exact p2b3
  · exact p2b4

theorem menu3 : Menu 0xfbd0b888 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p3b0
  · exact p3b1
  · exact p3b2
  · exact p3b3
  · exact p3b4

theorem menu4 : Menu 0xfee8e088 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p4b0
  · exact p4b1
  · exact p4b2
  · exact p4b3
  · exact p4b4

theorem menu5 : Menu 0xfbd8e088 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p5b0
  · exact p5b1
  · exact p5b2
  · exact p5b3
  · exact p5b4

theorem menu6 : Menu 0xbb88f1d0 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p6b0
  · exact p6b1
  · exact p6b2
  · exact p6b3
  · exact p6b4

theorem menu7 : Menu 0xfec8e0a8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p7b0
  · exact p7b1
  · exact p7b2
  · exact p7b3
  · exact p7b4

theorem menu8 : Menu 0xfdc8e0a8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p8b0
  · exact p8b1
  · exact p8b2
  · exact p8b3
  · exact p8b4

theorem menu9 : Menu 0xfde8c0a8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p9b0
  · exact p9b1
  · exact p9b2
  · exact p9b3
  · exact p9b4

theorem menu10 : Menu 0xfde8a0c8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p10b0
  · exact p10b1
  · exact p10b2
  · exact p10b3
  · exact p10b4

theorem menu11 : Menu 0xfbd8a0c8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p11b0
  · exact p11b1
  · exact p11b2
  · exact p11b3
  · exact p11b4

theorem menu12 : Menu 0xfbd880d8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p12b0
  · exact p12b1
  · exact p12b2
  · exact p12b3
  · exact p12b4

theorem menu13 : Menu 0xfbd840d8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p13b0
  · exact p13b1
  · exact p13b2
  · exact p13b3
  · exact p13b4

theorem menu14 : Menu 0xfea8c0e8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p14b0
  · exact p14b1
  · exact p14b2
  · exact p14b3
  · exact p14b4

theorem menu15 : Menu 0xfee880e8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p15b0
  · exact p15b1
  · exact p15b2
  · exact p15b3
  · exact p15b4

theorem menu16 : Menu 0xfde820e8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p16b0
  · exact p16b1
  · exact p16b2
  · exact p16b3
  · exact p16b4

theorem menu17 : Menu 0xfbd81350 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p17b0
  · exact p17b1
  · exact p17b2
  · exact p17b3
  · exact p17b4

theorem menu18 : Menu 0xe2c0fea8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p18b0
  · exact p18b1
  · exact p18b2
  · exact p18b3
  · exact p18b4

theorem menu19 : Menu 0x3a08fbd8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p19b0
  · exact p19b1
  · exact p19b2
  · exact p19b3
  · exact p19b4

theorem menu20 : Menu 0xfbd8e240 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p20b0
  · exact p20b1
  · exact p20b2
  · exact p20b3
  · exact p20b4

theorem menu21 : Menu 0x2e20fee8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p21b0
  · exact p21b1
  · exact p21b2
  · exact p21b3
  · exact p21b4

theorem menu22 : Menu 0xfec8a2e0 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p22b0
  · exact p22b1
  · exact p22b2
  · exact p22b3
  · exact p22b4

theorem menu23 : Menu 0xfe88e2e0 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p23b0
  · exact p23b1
  · exact p23b2
  · exact p23b3
  · exact p23b4

theorem menu24 : Menu 0xddc0f8a8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p24b0
  · exact p24b1
  · exact p24b2
  · exact p24b3
  · exact p24b4

theorem menu25 : Menu 0xe840fde8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p25b0
  · exact p25b1
  · exact p25b2
  · exact p25b3
  · exact p25b4

theorem menu26 : Menu 0x7110fbd8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p26b0
  · exact p26b1
  · exact p26b2
  · exact p26b3
  · exact p26b4

theorem menu27 : Menu 0x7210fbd8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p27b0
  · exact p27b1
  · exact p27b2
  · exact p27b3
  · exact p27b4

theorem menu28 : Menu 0x1b10fbd8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p28b0
  · exact p28b1
  · exact p28b2
  · exact p28b3
  · exact p28b4

theorem menu29 : Menu 0xd810fbd8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p29b0
  · exact p29b1
  · exact p29b2
  · exact p29b3
  · exact p29b4

theorem menu30 : Menu 0x5310fbd8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p30b0
  · exact p30b1
  · exact p30b2
  · exact p30b3
  · exact p30b4

theorem menu31 : Menu 0xfde8e440 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p31b0
  · exact p31b1
  · exact p31b2
  · exact p31b3
  · exact p31b4

theorem menu32 : Menu 0xfde8c580 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p32b0
  · exact p32b1
  · exact p32b2
  · exact p32b3
  · exact p32b4

theorem menu33 : Menu 0x3a10fbd8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p33b0
  · exact p33b1
  · exact p33b2
  · exact p33b3
  · exact p33b4

theorem menu34 : Menu 0xfee8e880 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p34b0
  · exact p34b1
  · exact p34b2
  · exact p34b3
  · exact p34b4

theorem menu35 : Menu 0xfbd0a8c8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p35b0
  · exact p35b1
  · exact p35b2
  · exact p35b3
  · exact p35b4

theorem menu36 : Menu 0xfbd808d8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p36b0
  · exact p36b1
  · exact p36b2
  · exact p36b3
  · exact p36b4

theorem menu37 : Menu 0xfdc0a8e8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p37b0
  · exact p37b1
  · exact p37b2
  · exact p37b3
  · exact p37b4

theorem menu38 : Menu 0xfde84d08 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p38b0
  · exact p38b1
  · exact p38b2
  · exact p38b3
  · exact p38b4

theorem menu39 : Menu 0xcac8fb50 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p39b0
  · exact p39b1
  · exact p39b2
  · exact p39b3
  · exact p39b4

theorem menu40 : Menu 0xfbd08ac8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p40b0
  · exact p40b1
  · exact p40b2
  · exact p40b3
  · exact p40b4

theorem menu41 : Menu 0xfbc8a098 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p41b0
  · exact p41b1
  · exact p41b2
  · exact p41b3
  · exact p41b4

theorem menu42 : Menu 0xfbd82098 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p42b0
  · exact p42b1
  · exact p42b2
  · exact p42b3
  · exact p42b4

theorem menu43 : Menu 0xfaa80ce8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p43b0
  · exact p43b1
  · exact p43b2
  · exact p43b3
  · exact p43b4

theorem menu44 : Menu 0x1d087f68 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p44b0
  · exact p44b1
  · exact p44b2
  · exact p44b3
  · exact p44b4

theorem menu45 : Menu 0x71207f68 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p45b0
  · exact p45b1
  · exact p45b2
  · exact p45b3
  · exact p45b4

theorem menu46 : Menu 0xe48fea8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p46b0
  · exact p46b1
  · exact p46b2
  · exact p46b3
  · exact p46b4

theorem menu47 : Menu 0x74107778 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p47b0
  · exact p47b1
  · exact p47b2
  · exact p47b3
  · exact p47b4

theorem menu48 : Menu 0x77782270 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p48b0
  · exact p48b1
  · exact p48b2
  · exact p48b3
  · exact p48b4

theorem menu49 : Menu 0xfde04548 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p49b0
  · exact p49b1
  · exact p49b2
  · exact p49b3
  · exact p49b4

theorem menu50 : Menu 0xfce8a980 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p50b0
  · exact p50b1
  · exact p50b2
  · exact p50b3
  · exact p50b4

theorem menu51 : Menu 0x77782038 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p51b0
  · exact p51b1
  · exact p51b2
  · exact p51b3
  · exact p51b4

theorem menu52 : Menu 0x3a287f40 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p52b0
  · exact p52b1
  · exact p52b2
  · exact p52b3
  · exact p52b4

theorem menu53 : Menu 0xe287f48 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p53b0
  · exact p53b1
  · exact p53b2
  · exact p53b3
  · exact p53b4

theorem menu54 : Menu 0x51607f48 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p54b0
  · exact p54b1
  · exact p54b2
  · exact p54b3
  · exact p54b4

theorem menu55 : Menu 0x7f684068 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p55b0
  · exact p55b1
  · exact p55b2
  · exact p55b3
  · exact p55b4

theorem menu56 : Menu 0x77784068 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p56b0
  · exact p56b1
  · exact p56b2
  · exact p56b3
  · exact p56b4

theorem menu57 : Menu 0x77704078 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p57b0
  · exact p57b1
  · exact p57b2
  · exact p57b3
  · exact p57b4

theorem menu58 : Menu 0x11607f68 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p58b0
  · exact p58b1
  · exact p58b2
  · exact p58b3
  · exact p58b4

theorem menu59 : Menu 0xfbd80118 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p59b0
  · exact p59b1
  · exact p59b2
  · exact p59b3
  · exact p59b4

theorem menu60 : Menu 0xfde80128 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p60b0
  · exact p60b1
  · exact p60b2
  · exact p60b3
  · exact p60b4

theorem menu61 : Menu 0xfce801a8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p61b0
  · exact p61b1
  · exact p61b2
  · exact p61b3
  · exact p61b4

theorem menu62 : Menu 0xfee80228 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p62b0
  · exact p62b1
  · exact p62b2
  · exact p62b3
  · exact p62b4

theorem menu63 : Menu 0x7f682260 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p63b0
  · exact p63b1
  · exact p63b2
  · exact p63b3
  · exact p63b4

theorem menu64 : Menu 0xf1503398 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p64b0
  · exact p64b1
  · exact p64b2
  · exact p64b3
  · exact p64b4

theorem menu65 : Menu 0x75703708 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p65b0
  · exact p65b1
  · exact p65b2
  · exact p65b3
  · exact p65b4

theorem menu66 : Menu 0x5e48eca0 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p66b0
  · exact p66b1
  · exact p66b2
  · exact p66b3
  · exact p66b4

theorem menu67 : Menu 0x77786008 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p67b0
  · exact p67b1
  · exact p67b2
  · exact p67b3
  · exact p67b4

theorem menu68 : Menu 0x7f486028 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p68b0
  · exact p68b1
  · exact p68b2
  · exact p68b3
  · exact p68b4

theorem menu69 : Menu 0xe8e801e8 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p69b0
  · exact p69b1
  · exact p69b2
  · exact p69b3
  · exact p69b4

theorem menu70 : Menu 0x77780248 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p70b0
  · exact p70b1
  · exact p70b2
  · exact p70b3
  · exact p70b4

theorem menu71 : Menu 0x5386248 := by
  intro b hb
  simp only [ends4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact p71b0
  · exact p71b1
  · exact p71b2
  · exact p71b3
  · exact p71b4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem all_menus : ∀ a ∈ ends5, Menu a := by
  intro a ha
  simp only [ends5,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact menu0
  · exact menu1
  · exact menu2
  · exact menu3
  · exact menu4
  · exact menu5
  · exact menu6
  · exact menu7
  · exact menu8
  · exact menu9
  · exact menu10
  · exact menu11
  · exact menu12
  · exact menu13
  · exact menu14
  · exact menu15
  · exact menu16
  · exact menu17
  · exact menu18
  · exact menu19
  · exact menu20
  · exact menu21
  · exact menu22
  · exact menu23
  · exact menu24
  · exact menu25
  · exact menu26
  · exact menu27
  · exact menu28
  · exact menu29
  · exact menu30
  · exact menu31
  · exact menu32
  · exact menu33
  · exact menu34
  · exact menu35
  · exact menu36
  · exact menu37
  · exact menu38
  · exact menu39
  · exact menu40
  · exact menu41
  · exact menu42
  · exact menu43
  · exact menu44
  · exact menu45
  · exact menu46
  · exact menu47
  · exact menu48
  · exact menu49
  · exact menu50
  · exact menu51
  · exact menu52
  · exact menu53
  · exact menu54
  · exact menu55
  · exact menu56
  · exact menu57
  · exact menu58
  · exact menu59
  · exact menu60
  · exact menu61
  · exact menu62
  · exact menu63
  · exact menu64
  · exact menu65
  · exact menu66
  · exact menu67
  · exact menu68
  · exact menu69
  · exact menu70
  · exact menu71

end NineVC


theorem Conjectures.SampleCompression.NinePointVcTwo : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  exact (∀ H : Set (Fin 9 → Bool), vc (Fin 9) H 2 → comp (Fin 9) H 2) ∧
    ∃ H : Set (Fin 9 → Bool), vc (Fin 9) H 2 ∧ ¬ comp (Fin 9) H 1) := by
  exact ⟨NineVC.reduce NineVC.root5 NineVC.root4 NineVC.all_menus,NineVC.lower⟩
