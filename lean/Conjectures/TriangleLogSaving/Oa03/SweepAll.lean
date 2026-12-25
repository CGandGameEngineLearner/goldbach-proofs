import Conjectures.TriangleLogSaving.Oa03.Classify
import Conjectures.TriangleLogSaving.Oa03.Grid0
import Conjectures.TriangleLogSaving.Oa03.Grid1
import Conjectures.TriangleLogSaving.Oa03.Grid2
import Conjectures.TriangleLogSaving.Oa03.Grid3
import Conjectures.TriangleLogSaving.Oa03.Grid4
import Conjectures.TriangleLogSaving.Oa03.Grid5
import Conjectures.TriangleLogSaving.Oa03.Grid6
import Conjectures.TriangleLogSaving.Oa03.Grid7

open Finset WOa01
namespace WOa03

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma sweepAll : ∀ a ∈ range 2, ∀ b ∈ range 8, ∀ c ∈ range 4, sweepAlt a b c = true := by
  intro a ha b hb c hc
  simp only [mem_range] at ha hb hc
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  have ec : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ec with rfl|rfl|rfl|rfl
  · exact alt_of_sweep sweep000
  · exact alt_of_sweep sweep001
  · exact alt_of_sweep sweep002
  · exact alt_of_sweep sweep003
  · exact alt_of_sweep sweep010
  · exact alt_of_sweep sweep011
  · exact alt_of_sweep sweep012
  · exact alt_of_sweep sweep013
  · exact alt_of_sweep sweep020
  · exact alt_of_sweep sweep021
  · exact alt_of_sweep sweep022
  · exact alt_of_sweep sweep023
  · exact alt_of_sweep sweep030
  · exact alt_of_sweep sweep031
  · exact alt_of_sweep sweep032
  · exact alt_of_sweep sweep033
  · exact alt_of_sweep sweep040
  · exact alt_of_sweep sweep041
  · exact alt_of_sweep sweep042
  · exact alt_of_sweep sweep043
  · exact alt_of_sweep sweep050
  · exact alt_of_sweep sweep051
  · exact alt_of_sweep sweep052
  · exact alt_of_sweep sweep053
  · exact alt_of_sweep sweep060
  · exact alt_of_sweep sweep061
  · exact alt_of_sweep sweep062
  · exact alt_of_sweep sweep063
  · exact alt_of_sweep sweep070
  · exact alt_of_sweep sweep071
  · exact alt_of_sweep sweep072
  · exact alt_of_sweep sweep073
  · exact alt_of_sweep sweep100
  · exact alt_of_sweep sweep101
  · exact sweep102
  · exact alt_of_sweep sweep103
  · exact alt_of_sweep sweep110
  · exact alt_of_sweep sweep111
  · exact alt_of_sweep sweep112
  · exact alt_of_sweep sweep113
  · exact alt_of_sweep sweep120
  · exact alt_of_sweep sweep121
  · exact alt_of_sweep sweep122
  · exact alt_of_sweep sweep123
  · exact alt_of_sweep sweep130
  · exact alt_of_sweep sweep131
  · exact alt_of_sweep sweep132
  · exact alt_of_sweep sweep133
  · exact alt_of_sweep sweep140
  · exact alt_of_sweep sweep141
  · exact alt_of_sweep sweep142
  · exact alt_of_sweep sweep143
  · exact alt_of_sweep sweep150
  · exact alt_of_sweep sweep151
  · exact alt_of_sweep sweep152
  · exact alt_of_sweep sweep153
  · exact alt_of_sweep sweep160
  · exact alt_of_sweep sweep161
  · exact alt_of_sweep sweep162
  · exact alt_of_sweep sweep163
  · exact alt_of_sweep sweep170
  · exact alt_of_sweep sweep171
  · exact alt_of_sweep sweep172
  · exact alt_of_sweep sweep173

end WOa03
