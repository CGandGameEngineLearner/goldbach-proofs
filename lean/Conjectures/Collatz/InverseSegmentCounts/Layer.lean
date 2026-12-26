import Conjectures.Collatz.InverseSegmentCounts.Segments
import Conjectures.Collatz.InverseSegmentCounts.Base.Ordinary

namespace ISEG
open Finset Branch26

def valid (k n : ℕ) := 0 < n ∧ ∃ L : ℕ, 4 ≤ L ∧
  k ≤ 3^(L*(L+1)/2) ∧ 3^(L+4)*k ≤ n

def lower (k n : ℕ) := n.choose k * (n-13*k)
def upper (k n : ℕ) := n.choose k * (n+13*k)

variable {k n y i : ℕ}

private theorem clear_scale {S : ℕ} (hn : 0 < n)
    (h : |(S:ℝ) - (n.choose k:ℝ)| ≤ 13 * ((k:ℝ)/n) * (n.choose k:ℝ)) :
    lower k n ≤ S*n ∧ S*n ≤ upper k n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right h hn'.le
  rw [show 13*((k:ℝ)/n)*(n.choose k:ℝ)*n = (n.choose k:ℝ)*(13*k) by field_simp,
    ← abs_of_pos hn',← abs_mul,abs_le] at hm
  constructor
  · rw [lower,Nat.mul_sub,Nat.sub_le_iff_le_add]
    have h' : (n.choose k:ℝ)*n ≤ (S:ℝ)*n + (n.choose k:ℝ)*(13*k) := by linarith
    exact_mod_cast h'
  · unfold upper
    have h' : (S:ℝ)*n ≤ (n.choose k:ℝ)*(n+13*k) := by linarith
    exact_mod_cast h'

private theorem layer_zero (hy : 0 < y) (hz : 0 < i → y % 3 ≠ 0) (n : ℕ) :
    scale i 0 * (layer i 0 n y).card = 1 := by
  by_cases hi : i = 0
  · rw [layer,scale,ite_eq_left hi,ite_eq_left hi]
    have h : (IEB.fibre 0 n y).card = 1 := IEB.even_count n y hy
    simp [h,factor]
  · rw [layer,scale,ite_eq_right hi,ite_eq_right hi,unit_zero n y (hz (by omega))]
    simp

theorem layer_bound (hv : valid k n) (hy : 0 < y) (hz : 0 < i+k → y % 3 ≠ 0) :
    lower k n ≤ scale i k * (layer i k n y).card * n ∧
    scale i k * (layer i k n y).card * n ≤ upper k n := by
  by_cases hk : 0 < k
  · obtain ⟨hp,L,hl,hc,hn⟩ := hv
    apply clear_scale hp
    have hunit := hz (by omega)
    by_cases hi : i = 0
    · have he : ((scale i k * (layer i k n y).card:ℕ):ℝ) = (IEB.scaled k n y:ℝ) := by
        simp only [scale,layer,ite_eq_left hi,factor,ite_eq_right hk.ne',IEB.scaled]
        change ((2*3^(k-1)*F k n y : ℕ):ℝ) = _
        push_cast
        rfl
      rw [he]
      exact IEB.ordinary_bound hk hl hc hn hunit
    · have he : ((scale i k * (layer i k n y).card:ℕ):ℝ) = (MX.F k 0 n y:ℝ) := by
        rw [unit_eq _ _ _ hunit]
        simp only [scale,layer,ite_eq_right hi]
        push_cast
        rfl
      rw [he]
      exact IEB.unit_bound hk hl hc hn hunit
  · have hk0 : k = 0 := by omega
    subst k
    rw [layer_zero hy (by simpa using hz)]
    simp [lower,upper]

end ISEG
