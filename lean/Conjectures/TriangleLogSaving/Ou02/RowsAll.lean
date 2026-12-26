import Conjectures.TriangleLogSaving.Ou02.Row

namespace OU02.Deduce
open Finset

/- Number the twelve fixed additions after the original tape. -/
def extra : ℕ → Finset ℕ
  | 175 => {12,142}
  | 176 => {80,86,90}
  | 177 => {83,119,132}
  | 178 => {0,17,30,63,135,141}
  | 179 => {124,126,169}
  | 180 => {46,121,131,164}
  | 181 => {55,134,148}
  | 182 => {83,91,135,139,158}
  | 183 => {0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170}
  | 184 => {164,165}
  | 185 => {21,34,35,63,67,76,78,85,89,99,158,160}
  | 186 => {37,43}
  | _ => ∅

def code (i : ℕ) := if i < 175 then K.code false i else mark (extra i)
def cut (i : ℕ) := if i < 175 then r i else extra i

def Good (i : ℕ) : Prop := i < 187 ∧ i ∉ L

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem additional : ∀ i ∈ Ico 175 187, extra i ∈ H₀ := by decide +kernel

theorem cut_in {i : ℕ} (hi : Good i) : cut i ∈ M₀ := by
  by_cases t : i < 175
  · rw [cut,ite_eq_left t]
    exact mem_union_left _ (mem_image_of_mem r (mem_sdiff.mpr ⟨mem_range.mpr t,hi.2⟩))
  rw [cut,ite_eq_right t]
  exact mem_union_right _ (additional i (mem_Ico.mpr ⟨le_of_not_gt t,hi.1⟩))

theorem cut_code {i : ℕ} (hi : Good i) : mark (cut i) = code i := by
  by_cases t : i < 175
  · simp only [cut,code,ite_eq_left t]
    exact mark_row (mem_sdiff.mpr ⟨mem_range.mpr t,hi.2⟩)
  simp only [cut,code,ite_eq_right t]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
private theorem unique :
    (((List.range 187).filter (fun i => decide (i ∉ L))).map code).Nodup := by
  decide +kernel

theorem inj {i j : ℕ} (hi : Good i) (hj : Good j) (e : cut i = cut j) : i = j := by
  apply List.inj_on_of_nodup_map unique
    (List.mem_filter.mpr ⟨List.mem_range.mpr hi.1,decide_eq_true hi.2⟩)
    (List.mem_filter.mpr ⟨List.mem_range.mpr hj.1,decide_eq_true hj.2⟩)
  rw [← cut_code hi,← cut_code hj,e]

end OU02.Deduce
