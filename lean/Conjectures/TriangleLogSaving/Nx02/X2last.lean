import Conjectures.TriangleLogSaving.Nx02.X2necessary
import Conjectures.TriangleLogSaving.Nx02.X2four

namespace X2
open XFour Finset

theorem last (w v u z : ℕ → ℝ) (h : tri w v u) (hz : pos z) (hwz : agree w z) :
    eqD z w ∨ eqD z v ∨ eqD z u := by
  by_contra nz
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,f,g,q⟩ := classify h
  have l := fourth h hz hwz nz ha hb hc ab ac bc f g q
  have e := cancelPair h.1.2.2.1 ha hb ab f rel nullrow
  have m := cancelPair h.2.1.2.2.1 ha hc ac g rel nullrow
  have n := cancelPair hwz hb hc bc l rel nullrow
  have ne : (rel a : ℝ) * sc w (r a) ≠ 0 :=
    mul_ne_zero (rn a ha) (nonzero h.1.2.2.1 (by rw [f]; simp))
  apply ne
  linear_combination (e + m - n) / 2

end X2
