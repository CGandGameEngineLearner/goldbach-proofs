import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Frames

namespace Summit.OK4
open Summit.Gale Finset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem entry_bound : ∀ i ∈ I, ∀ j : Fin 5, |(g i).get j| ≤ 128 := by
  decide +kernel

/-- There are 120 terms in the determinant, each bounded by 128⁵. -/
private theorem det_estimate (M : Matrix (Fin 5) (Fin 5) ℤ)
    (h : ∀ i j, |M i j| ≤ 128) : |M.det| < (2:ℤ)^63 := by
  have term (σ : Equiv.Perm (Fin 5)) :
      |(Equiv.Perm.sign σ : ℤ) * ∏ j, M (σ j) j| ≤ ∏ _j : Fin 5, (128 : ℤ) := by
    rw [abs_mul, Equiv.Perm.sign_abs, one_mul, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => h (σ j) j)
  rw [Matrix.det_apply']
  simp only [Int.cast_id]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (sum_le_sum (fun σ _ => term σ)).trans_lt ?_
  norm_num [Fintype.card_perm, Nat.factorial]

theorem det_small {a b c x y : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hx : x ∈ I) (hy : y ∈ I) :
    |dot (normal (g a) (g b) (g c) (g x)) (g y)| < (2:ℤ)^63 := by
  rw [← dot_det]
  apply det_estimate
  intro i j
  fin_cases i
  · exact entry_bound y hy j
  · exact entry_bound a ha j
  · exact entry_bound b hb j
  · exact entry_bound c hc j
  · exact entry_bound x hx j

theorem det_add (a b c u v w : V) (k : ℤ) :
    dot (normal a b c ⟨u.u0+k*v.u0,u.u1+k*v.u1,u.u2+k*v.u2,u.u3+k*v.u3,u.u4+k*v.u4⟩) w =
      dot (normal a b c u) w + k * dot (normal a b c v) w := by
  let M := square a b c u w
  have place (z : V) : square a b c z w = M.updateRow 4 z.get := by
    ext i j
    fin_cases i <;> rfl
  have linear : (V.mk (u.u0+k*v.u0) (u.u1+k*v.u1) (u.u2+k*v.u2)
      (u.u3+k*v.u3) (u.u4+k*v.u4)).get = u.get + k • v.get := by
    funext i
    fin_cases i <;> rfl
  simp only [← dot_det, place, linear, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]

end Summit.OK4
