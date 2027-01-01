import Conjectures.TriangleLogSaving.Gq10.Proto

-- Adapted from our GQ05 Ground for wider perturbations.
-- Adapted from our private GL06 Ground for zero offset and anchor 4.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ


theorem space {N : ℕ} {v : V} (h : RangeData N v) (k : K) :
    test k v ∈ Set.Icc (8*(N:ℤ)) (15*N) := by
  have ds := h.ds
  have ex : 0 ≤ extra v k.1 ∧ extra v k.1 ≤ S v := by
    generalize k.1 = j
    fin_cases j <;> simp [extra] <;> omega
  have tg : k.2 ≠ 2 → -S v ≤ tag v k.2 ∧ tag v k.2 ≤ S v := by
    generalize k.2 = j
    fin_cases j <;> simp [tag] <;> omega
  have hh := h.hh
  have ss := h.ss
  have xx := h.xx (groupOf k.1)
  rw [Set.mem_Icc,test,row]
  split
  · omega
  · rename_i he
    have := tg he
    omega

private theorem sampleRange {T : ℕ} (ht : 1 ≤ T) (v : V)
    (b : ∀ i, |v i - model T i| ≤ 10750*(T:ℤ)) : RangeData (scale*T) v := by
  have bh : |H v - (20*(100000000000*(T:ℤ))+6)| ≤ 10750*T := by
    simpa [H,model,scale,mul_assoc] using b 0
  have bs : |S v - (1000000000*(T:ℤ)+6)| ≤ 10750*T := by
    simpa [S,model] using b 1
  rw [abs_le] at bh bs
  have bx (i : Fin 7) :
      |X v i - (1100000000000*(T:ℤ)+i.val*(5000000000*(T:ℤ)))| ≤ 11250*T := by
    have hx := b ⟨i.val+5, by omega⟩
    fin_cases i <;> simp [X,model,scale,abs_le] at hx ⊢ <;> omega
  unfold scale
  constructor
  · omega
  · push_cast; omega
  · push_cast; omega
  · have h0 := b 2
    have h1 := b 3
    have h2 := b 4
    simp [D,model,abs_le] at h0 h1 h2 ⊢
    omega
  · intro i
    have h := abs_le.mp (bx i)
    have hm := mul_le_mul_of_nonneg_right
      (show (i.val:ℤ) ≤ 6 by omega) (show (0:ℤ) ≤ 5000000000*T by positivity)
    have hn : (0:ℤ) ≤ i.val*(5000000000*(T:ℤ)) := by positivity
    push_cast
    omega
  · intro i j hij
    have hi := abs_le.mp (bx i)
    have hj := abs_le.mp (bx j)
    have hm := mul_le_mul_of_nonneg_right
      (show (i.val:ℤ)+1 ≤ j.val by omega) (show (0:ℤ) ≤ 5000000000*T by positivity)
    rw [add_mul,one_mul] at hm
    omega

theorem place {T : ℕ} (ht : 1 ≤ T) {v w : V} (hv : ValidBase T v)
    (hz : ∀ i, |w i - v i| ≤ 750*(T:ℤ)) : RangeData (scale*T) w := by
  apply sampleRange ht
  intro i
  have h := abs_le.mp (hv.1 i)
  have g := abs_le.mp (hz i)
  rw [abs_le]
  omega

end DenseQ
