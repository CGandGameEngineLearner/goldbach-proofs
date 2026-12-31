import Conjectures.TriangleLogSaving.Gv01.FormalFit
import Conjectures.TriangleLogSaving.Gv01.ExcludeSound
import Conjectures.TriangleLogSaving.Gv01.Tiny

namespace GV01
open Finset

theorem review_sound {x y a b : ℕ → ℕ} {d n X Y : ℕ}
    (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (hX : ∀ i < 62, (347893405697 : ℕ).testBit i = true ↔ x i = 1)
    (hY : ∀ i < 62, (587754944350650881 : ℕ).testBit i = true ↔ y i = 1)
    (hp : ∀ i < d, a i = x i ∧ b i = y i)
    (hdiff : a d ≠ x d ∨ b d ≠ y d)
    (hc : ∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
      ∑ j ∈ range (k+1), a j * b (k-j))
    (hd : 10 ≤ d) (hd' : d < 1999986)
    (hn : n = min 62 (1999986 - d))
    (hX' : X = packOf n (fun i => x (d+i)))
    (hY' : Y = packOf n (fun i => y (d+i)))
    (hok : review d n X Y = true) : False := by
  by_cases tiny : d = 11 ∨ d = 24
  · exact tiny_sound hx hy ha hb hX hY hp hdiff hc tiny
  have h0 : x 0 = 1 := (hX 0 (by decide)).mp (by rfl)
  have h1 : y 0 = 1 := (hY 0 (by decide)).mp (by rfl)
  have he := local_conv hp (show 0 < d by omega) (hc (d+0) (by omega))
  simp only [zero_add,sum_range_one,Nat.sub_zero,Nat.add_zero,h0,h1,one_mul] at he
  have hx' := hx d
  have hy' := hy d
  have ha' := ha d
  have hb' := hb d
  have hu : X % 16 = b (d+0) := by
    rw [hX', pack_first (by omega) (by simpa using hx')]
    change x d = b d
    omega
  have hv : Y % 16 = a (d+0) := by
    rw [hY', pack_first (by omega) (by simpa using hy')]
    change y d = a d
    omega
  refine review_contra (n := n) (f := fun i => b (d+i)) (g := fun i => a (d+i))
    (by omega) (by omega) tiny (fun i => hb _) (fun i => ha _) hu hv (by change b d ≠ a d; omega) ?_ hok
  rw [hX',hY']
  exact local_fits (readyX hx hX) (readyY hy hY) hp hc hn

end GV01
