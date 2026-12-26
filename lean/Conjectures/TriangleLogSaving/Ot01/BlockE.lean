import Conjectures.TriangleLogSaving.Ot01.BlockA
import Conjectures.TriangleLogSaving.Ot01.BlockB
import Conjectures.TriangleLogSaving.Ot01.BlockC
import Conjectures.TriangleLogSaving.Ot01.BlockD

namespace OT01.Deduce
open OR03.Sweep

theorem block0 : sealed reject at0 := chunk code0

theorem block1 : sealed reject at1 := by
  apply verified _ code1
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block0

theorem block2 : sealed reject at2 := by
  apply verified _ code2
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block1

theorem block3 : sealed reject at3 := by
  apply verified _ code3
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block2

theorem block4 : sealed reject at4 := by
  apply verified _ code4
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block3

theorem block5 : sealed reject at5 := by
  apply verified _ code5
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block4

theorem block6 : sealed reject at6 := by
  apply verified _ code6
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block5

theorem block7 : sealed reject at7 := by
  apply verified _ code7
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block6

theorem block8 : sealed reject at8 := chunk code8

theorem block9 : sealed reject at9 := by
  apply verified _ code9
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact block7
  · exact block8

theorem block10 : sealed reject at10 := by
  apply verified _ code10
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block9

theorem block11 : sealed reject at11 := by
  apply verified _ code11
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block10

theorem block12 : sealed reject at12 := by
  apply verified _ code12
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block11

theorem block13 : sealed reject at13 := by
  apply verified _ code13
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block12

theorem block14 : sealed reject at14 := by
  apply verified _ code14
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block13

theorem block15 : sealed reject at15 := chunk code15

theorem block16 : sealed reject at16 := by
  apply verified _ code16
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact block14
  · exact block15

theorem block17 : sealed reject at17 := chunk code17

theorem block18 : sealed reject at18 := by
  apply verified _ code18
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact block16
  · exact block17

theorem block19 : sealed reject at19 := by
  apply verified _ code19
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block18

theorem block20 : sealed reject at20 := by
  apply verified _ code20
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block19

theorem block21 : sealed reject at21 := by
  apply verified _ code21
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block20

theorem block22 : sealed reject at22 := by
  apply verified _ code22
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block21

theorem block23 : sealed reject at23 := by
  apply verified _ code23
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block22

theorem block24 : sealed reject at24 := chunk code24

theorem block25 : sealed reject at25 := chunk code25

theorem block26 : sealed reject at26 := chunk code26

theorem block27 : sealed reject at27 := by
  apply verified _ code27
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact block23
  · exact block24
  · exact block25
  · exact block26

theorem block28 : sealed reject at28 := chunk code28

theorem block29 : sealed reject at29 := by
  apply verified _ code29
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block28

theorem block30 : sealed reject at30 := chunk code30

theorem block31 : sealed reject at31 := chunk code31

theorem block32 : sealed reject at32 := by
  apply verified _ code32
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block31

theorem block33 : sealed reject at33 := by
  apply verified _ code33
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block32

theorem block34 : sealed reject at34 := chunk code34

theorem block35 : sealed reject at35 := chunk code35

theorem block36 : sealed reject at36 := by
  apply verified _ code36
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block35

theorem block37 : sealed reject at37 := chunk code37

theorem block38 : sealed reject at38 := chunk code38

theorem block39 : sealed reject at39 := by
  apply verified _ code39
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst s
  exact block38

theorem block40 : sealed reject at40 := by
  apply verified _ code40
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact block37
  · exact block36
  · exact block39

theorem block41 : sealed reject at41 := by
  apply verified _ code41
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact block34
  · exact block40

theorem block42 : sealed reject at42 := by
  apply verified _ code42
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact block27
  · exact block29
  · exact block30
  · exact block33
  · exact block41

end OT01.Deduce
