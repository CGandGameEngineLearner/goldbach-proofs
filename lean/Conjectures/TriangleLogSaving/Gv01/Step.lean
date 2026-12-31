import Conjectures.TriangleLogSaving.Gv01.Residual

namespace GV01

theorem Fits.step {n r : ℕ} {f g : ℕ → ℕ} (h : Fits (n+1) r f g)
    (hn : n+1 ≤ 62) (c : ℕ) (hc : c + hX16 * f 0 + hY16 * g 0 ≡ 0 [MOD 16^62]) :
    Fits n ((r+c)/16) (fun i => f (i+1)) (fun i => g (i+1)) := by
  let s := hX16 * packOf n (fun i => f (i+1)) + hY16 * packOf n (fun i => g (i+1))
  have he : r + c ≡ 16 * s [MOD 16^(n+1)] := by
    unfold Fits at h
    apply (h.add_right c).trans
    rw [pack_succ n f, pack_succ n g]
    have ht := (hc.of_dvd (pow_dvd_pow 16 hn)).add_right (16*s)
    rw [zero_add] at ht
    apply Nat.ModEq.trans _ ht
    have eq : hX16 * (f 0 + 16 * packOf n (fun i => f (i+1))) +
        hY16 * (g 0 + 16 * packOf n (fun i => g (i+1))) + c =
        c + hX16 * f 0 + hY16 * g 0 + 16 * s := by unfold s; ring
    rw [eq]
  have hm : 16 ∣ 16^(n+1) := by rw [pow_succ']; exact dvd_mul_right _ _
  have hd : 16 ∣ (r+c) := Nat.modEq_zero_iff_dvd.mp
    ((he.of_dvd hm).trans (dvd_mul_right 16 s).modEq_zero_nat)
  rw [pow_succ'] at he
  apply Nat.ModEq.mul_left_cancel' (c := 16) (by decide)
  rw [Nat.mul_div_cancel' hd]
  exact he

end GV01
