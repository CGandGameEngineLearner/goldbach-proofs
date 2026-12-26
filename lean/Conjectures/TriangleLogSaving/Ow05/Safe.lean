import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Proof0
import Conjectures.TriangleLogSaving.Ow05.Proof1
import Conjectures.TriangleLogSaving.Ow05.Proof2
import Conjectures.TriangleLogSaving.Ow05.Proof3
import Conjectures.TriangleLogSaving.Ow05.Proof4
import Conjectures.TriangleLogSaving.Ow05.Table
import Conjectures.TriangleLogSaving.Ow05.Tree

/- WAll -/

namespace F.Run

set_option maxRecDepth 4096 in
theorem start : audit 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all sub = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 19 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch0,batch1,batch2,batch3,batch4,Bool.and_self]

end F.Run

/- WSafe -/

namespace F.Run
open Finset
theorem survives : safe pos (M0 ∪ fixedThree) := by
  intro C hc f g pf pg he
  rw [← table] at hc he
  obtain ⟨e,heme,rfl⟩ := mem_image.mp hc
  let z := fun x => f x - g x
  have bal (i : ℕ) (hi : i ∈ range 184) (hn : noisy z e i) :
      lin (row i) (fun x => f x + g x) = 0 := by
    have hx := he (row i) (mem_erase.mpr ⟨row_ne i hi e heme hn.1,mem_image_of_mem row hi⟩)
    have nz : lin (row i) f - lin (row i) g ≠ 0 := by rw [← sub_lin]; exact hn.2
    rw [sum_lin]
    apply (mul_eq_zero.mp (show (lin (row i) f - lin (row i) g) *
      (lin (row i) f + lin (row i) g) = 0 by nlinarith [hx])).resolve_left nz
  have cross : linked z e := fun i hi j hj ne a b =>
    TQuad.adj_ok (fun x hx => add_pos (pf x hx) (pg x hx))
      (bal i hi a) (bal j hj b) (row_ne i hi j hj ne)
  have hz := clear z e cross 3 [] pool start fun i hi _ _ => List.mem_range.mpr (mem_range.mp hi)
  have hd : ∀ x ∈ D, z x = 0 := by
    apply Twin.baseRank
    intro i hi
    have hi' : i < 181 := mem_range.mp hi
    have eq : row i = Twin.row main i := by rw [row,sig,if_pos hi']; rfl
    rw [← eq]
    exact hz i (mem_range.mpr (by omega)) (by simp)
  exact fun x hx => sub_eq_zero.mp (hd x hx)
end F.Run
