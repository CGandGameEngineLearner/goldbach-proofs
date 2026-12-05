import FirstScan
import ResidualWindow

open Finset
namespace ButheAnchor.Seven

theorem residual_until {c : ℕ} (le : c ≤ 707106)
    (known : ∀ q, c<q → q≤707106 → TrueAt q) :
    Chebyshev.psi (A:ℝ)-logSum Table.supplied =
      ∑ j ∈ range c, (discrepancy (j+1):ℝ)*Real.log (j+1:ℕ) := by
  let f := fun j : ℕ => (discrepancy (j+1):ℝ)*Real.log (j+1:ℕ)
  rw [exact_residual]
  change (∑ j ∈ range 707106, f j)=∑ j ∈ range c, f j
  have split := sum_range_add f c (707106-c)
  rw [show c+(707106-c)=707106 by omega] at split
  rw [split]
  have gone : (∑ j ∈ range (707106-c), f (c+j))=0 := by
    apply sum_eq_zero
    intro j hj
    have lim := mem_range.mp hj
    have eq := known (c+j+1) (by omega) (by omega)
    have zero : discrepancy (c+j+1)=0 := sub_eq_zero.mpr eq.symm
    simp only [f,zero,Int.cast_zero,zero_mul]
  rw [gone,add_zero]

theorem residual639501 :
    Chebyshev.psi (A:ℝ)-logSum Table.supplied =
      ∑ j ∈ range 639501, (discrepancy (j+1):ℝ)*Real.log (j+1:ℕ) :=
  residual_until (by decide) (fun _ l h => Extended.tail639502 (by omega) (by dsimp [R]; omega))

end ButheAnchor.Seven
