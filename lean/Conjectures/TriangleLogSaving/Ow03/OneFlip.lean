import Conjectures.TriangleLogSaving.Ow03.One0
import Conjectures.TriangleLogSaving.Ow03.OneA
import Conjectures.TriangleLogSaving.Ow03.OneB
import Conjectures.TriangleLogSaving.Ow03.OneC
import Conjectures.TriangleLogSaving.Ow03.OneD
import Conjectures.TriangleLogSaving.Ow03.Sound

namespace OW03
open PairErasure Finset OV01 OV03 OW02

namespace One

set_option maxHeartbeats 1600000 in
private theorem all_scanned (i : ℕ) (hi : i ∈ I) : scan i = true := by
  have h : i < 181 := mem_range.mp hi
  by_cases h4 : i < 4
  · exact rows0 i (mem_Ico.mpr (by omega))
  by_cases h11 : i < 11
  · exact rows4 i (mem_Ico.mpr (by omega))
  by_cases h18 : i < 18
  · exact rows11 i (mem_Ico.mpr (by omega))
  by_cases h29 : i < 29
  · exact rows18 i (mem_Ico.mpr (by omega))
  by_cases h52 : i < 52
  · exact rows29 i (mem_Ico.mpr (by omega))
  by_cases h65 : i < 65
  · exact rows52 i (mem_Ico.mpr (by omega))
  by_cases h73 : i < 73
  · exact rows65 i (mem_Ico.mpr (by omega))
  by_cases h91 : i < 91
  · exact rows73 i (mem_Ico.mpr (by omega))
  by_cases h102 : i < 102
  · exact rows91 i (mem_Ico.mpr (by omega))
  by_cases h122 : i < 122
  · exact rows102 i (mem_Ico.mpr (by omega))
  by_cases h128 : i < 128
  · exact rows122 i (mem_Ico.mpr (by omega))
  by_cases h146 : i < 146
  · exact rows128 i (mem_Ico.mpr (by omega))
  exact rows146 i (mem_Ico.mpr (by omega))

private theorem covers {i j e t : ℕ} (he : e ∈ I) (ei : e ≠ i) (ej : e ≠ j)
    (ok : enough i j t = true) : t.testBit (slot e) = true := by
  have ht : (tags i j j &&& t) = tags i j j := beq_iff_eq.mp ok
  have h := congrArg (fun n : ℕ => n.testBit (slot e)) ht
  simpa only [Nat.testBit_and,tag_on he ei ej ej,Bool.true_and] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem verified : Checked := by
  intro i hi j hj ij edgeij a ha hitij b c bc hc ok e he ei ej
  have hb := bc.trans hc
  have test := List.all_eq_true.mp (all_scanned i hi) j (List.mem_range.mpr (mem_range.mp hj))
  simp only [ij,decide_true,edgeij,Bool.and_true,Bool.not_true,Bool.false_or] at test
  have step := List.all_eq_true.mp test a (List.mem_range.mpr ha)
  simp only [hitij,Bool.not_true,Bool.false_or] at step
  unfold accept at step
  have bit : (third i j b c).testBit (slot e) = true := by
    rw [third,Nat.testBit_or,Bool.or_eq_true]
    rcases Bool.or_eq_true_iff.mp step with m|m
    · left
      rw [second,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl (covers he ei ej m)
    have follow := List.all_eq_true.mp m b (List.mem_range.mpr hb)
    rcases Bool.or_eq_true_iff.mp follow with t|t
    · exact Or.inl (covers he ei ej t)
    have last := List.all_eq_true.mp t c (List.mem_range.mpr hc)
    simp only [bc,decide_true,ok,Bool.and_true,Bool.not_true,Bool.false_or] at last
    have finish := covers he ei ej last
    rwa [third,Nat.testBit_or,Bool.or_eq_true] at finish
  rw [third,second,first,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at bit
  rcases bit with (r|r)|r
  · exact Or.inl (mask3_sound small_u small_p small_q hi hj he r)
  · exact Or.inr (Or.inl (mask3_sound small_u small_p (small_fastR hb) hi hj he r))
  · exact Or.inr (Or.inr (mask3_sound small_u (small_fastR hb) (small_fastR hc) hi hj he r))

end One

theorem one_flip {b c d i j e : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (ok : good b c d = true) (hi : i ∈ I) (hj : j ∈ I) (he : e ∈ I) (ij : i ≠ j)
    (ed : edge i j = true) (u : ℕ → ℝ)
    (off : ∀ q ∈ I, q ≠ i → q ≠ j → q ≠ e → lin u q = 0)
    (h : (hit (OU02.winner b) (i,j) = true ∧ obs (OU02.winner c) u = 0 ∧ obs (OU02.winner d) u = 0) ∨
      (hit (OU02.winner c) (i,j) = true ∧ obs (OU02.winner b) u = 0 ∧ obs (OU02.winner d) u = 0) ∨
      (hit (OU02.winner d) (i,j) = true ∧ obs (OU02.winner b) u = 0 ∧ obs (OU02.winner c) u = 0)) :
    ∀ q ∈ I, lin u q = 0 := by
  exact One.conclude One.verified bc cd hd ok hi hj he ij ed u off h

end OW03
