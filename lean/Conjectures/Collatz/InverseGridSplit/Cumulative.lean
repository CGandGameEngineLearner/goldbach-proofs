import Conjectures.Collatz.InverseGridSplit.Grid

noncomputable section
namespace IGRID

variable {k y j : ℕ}

theorem cut_bound (hk : 3^10 ≤ k) (hy : Y k y) (hj : j ≤ idx k y) :
    |V k y j - value k (height k y j)| ≤ 125*scale k := by
  have hkp : 0 < k := by omega
  have hH := height_pos hkp hy hj
  have he := value_gap hkp (D:=2*height k y j) (by omega) le_rfl hH
  obtain ⟨hl,hu⟩ := sandwich hkp hy hj
  have h1 := (abs_le.mp (ball_approx hk hy hH)).1
  have h2 := (abs_le.mp (ball_approx hk hy (show 0 < 2*height k y j by omega))).2
  rw [abs_le]
  constructor
  · linarith only [hl,h1,scale_nonneg k]
  · linarith only [hu,h2,(abs_le.mp he).2]

theorem top_eq (hy : Y k y) : U k y (idx k y) = V k y (idx k y) := by
  rw [diff,mass_after hy (show idx k y < idx k y+1 by omega),sub_zero]

theorem top_bound (hk : 3^10 ≤ k) (hy : Y k y) :
    |U k y (idx k y) - value k (rem k y)| ≤ 125*scale k := by
  rw [top_eq hy,← end_height]
  exact cut_bound hk hy le_rfl

theorem pair_bound (hk : 3^10 ≤ k) (hy : Y k y) :
    |U k y (idx k y-1) + U k y (idx k y) - value k (rem k y + 3^k)| ≤
      125*scale k := by
  have hi := idx_pos hy
  have he := prev_height (show idx k y-1 < idx k y by omega)
  rw [Nat.sub_add_cancel hi,end_height] at he
  rw [top_eq hy,diff,Nat.sub_add_cancel hi,sub_add_cancel,← he]
  exact cut_bound hk hy (Nat.sub_le _ _)

theorem outside (hk : 3^10 ≤ k) (hy : Y k y) (hj : j ≠ idx k y)
    (hj' : j ≠ idx k y-1) : U k y j ≤ 251*scale k := by
  rw [diff]
  by_cases hu : idx k y < j
  · rw [mass_after hy hu,mass_after hy (show idx k y < j+1 by omega),sub_self]
    exact mul_nonneg (by norm_num) (scale_nonneg _)
  have h : j+1 < idx k y := by omega
  have he := prev_height (show j < idx k y by omega)
  have he' := prev_height h
  have h3 : 0 < 3^k := by positivity
  have hp := height_pos (by omega : 0 < k) hy h.le
  have hv := (abs_le.mp (value_gap (by omega : 0 < k) (D:=height k y j)
    (by omega) (by omega) hp)).2
  have h1 := (abs_le.mp (cut_bound hk hy (show j ≤ idx k y by omega))).2
  have h2 := (abs_le.mp (cut_bound hk hy h.le)).1
  linarith only [hv,h1,h2]

end IGRID
end
