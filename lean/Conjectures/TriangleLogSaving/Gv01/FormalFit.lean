import Conjectures.TriangleLogSaving.Gv01.Local
import Conjectures.TriangleLogSaving.Gv01.Ready
import Conjectures.TriangleLogSaving.Gv01.Residual
import Conjectures.TriangleLogSaving.Gv01.PackMult

namespace GV01
open Finset

lemma pack_first {n : ℕ} {f : ℕ → ℕ} (hn : 0 < n) (hf : f 0 ≤ 1) :
    packOf n f % 16 = f 0 := by
  have h := pack_mod (show 1 ≤ n from hn) f
  have hz : packOf 1 f = f 0 := by simp [packOf]
  rw [hz,Nat.ModEq,pow_one] at h
  omega

lemma local_fits {x y a b : ℕ → ℕ} {d n : ℕ}
    (hX : packOf 62 x = hX16) (hY : packOf 62 y = hY16)
    (hp : ∀ i < d, a i = x i ∧ b i = y i)
    (hc : ∀ k < 1999986, (∑ j ∈ range (k+1), x j * y (k-j)) =
      ∑ j ∈ range (k+1), a j * b (k-j))
    (hn : n = min 62 (1999986 - d)) :
    Fits (min d n) (packOf n (fun i => x (d+i)) * hY16 + packOf n (fun i => y (d+i)) * hX16)
      (fun i => b (d+i)) (fun i => a (d+i)) := by
  unfold Fits
  rw [← hX,← hY,mul_comm _ (packOf 62 y),mul_comm _ (packOf 62 x),add_comm]
  have hm : min d n ≤ 62 := by omega
  apply (pack_congr hm (min_le_right d n)).trans
  apply Nat.ModEq.trans _ (pack_congr hm (le_refl (min d n))).symm
  have he : packOf (min d n) (fun t => coeff x (fun i => y (d+i)) t +
        coeff y (fun i => x (d+i)) t) =
      packOf (min d n) (fun t => coeff x (fun i => b (d+i)) t +
        coeff y (fun i => a (d+i)) t) := by
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.mp ht
    have e := local_conv hp (show t < d by omega) (hc (d+t) (by omega))
    rw [sum_add_distrib,sum_add_distrib] at e
    exact congrArg ((16^t) * ·) e
  rw [he]

end GV01
