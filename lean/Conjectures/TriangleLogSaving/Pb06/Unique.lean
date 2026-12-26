import Conjectures.TriangleLogSaving.Ow05.Label
import Conjectures.TriangleLogSaving.Pb06.Master

namespace F.Cup.PB06
open Finset

private def key (v : ℕ) := min (v % 2^171) ((v ^^^ full) % 2^171)

private theorem paint_flip (v : ℕ) : paint (v ^^^ full) = D \ paint v := by
  ext x
  by_cases hx : x ∈ D
  · have hf : full.testBit x = true := by
      rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true (mem_range.mp hx)]
    simp [paint, Nat.testBit_xor, hx, hf]
  · simp [paint,hx]

private theorem key_flip (v : ℕ) : key (v ^^^ full) = key v := by
  unfold key
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, min_comm]

private theorem key_of_paint {v w : ℕ} (h : paint v = paint w) : key v = key w := by
  have hf : paint (v ^^^ full) = paint (w ^^^ full) := by rw [paint_flip, paint_flip, h]
  unfold key
  rw [Twin.same h, Twin.same hf]

private theorem key_of_axis {C : Finset ℕ} {i : ℕ} (hc : Axis C i) :
    ∃ v, C = paint v ∧ key v = key (extra i) := by
  rcases hc.2 with h|h
  · exact ⟨extra i,h,rfl⟩
  · exact ⟨extra i ^^^ full,h.trans (paint_flip _).symm,key_flip _⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem master_distinct :
    ∀ i ∈ masterIx, ∀ a ∈ List.range 4777, key (extra a) = key (extra i) → a = i := by
  decide +kernel

theorem axis_index {C : Finset ℕ} {i a : ℕ}
    (hi : i ∈ masterIx) (hci : Axis C i) (hca : Axis C a) : a = i := by
  apply master_distinct i hi a (List.mem_range.mpr hca.1)
  obtain ⟨v,hv,ev⟩ := key_of_axis hca
  obtain ⟨w,hw,ew⟩ := key_of_axis hci
  exact ev.symm.trans ((key_of_paint (hv.symm.trans hw)).trans ew)

end F.Cup.PB06
