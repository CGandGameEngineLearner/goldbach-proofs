import AnchorFrontier
import AbelResidual
import TailValues

open Finset
namespace ButheAnchor.Seven

noncomputable def openError : ℝ := ∑ j ∈ range 707106, (discrepancy (j+1):ℝ)*Real.log (j+1:ℕ)

theorem known_progressions {q : ℕ} (pos : 0 < q) (hi : q ≤ R)
    (div : 16384 ∣ q ∨ 16385 ∣ q) : discrepancy q=0 := by
  apply sub_eq_zero.mpr
  symm
  rcases div with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact Family16384.family (by omega) hi
  · exact Family16385.family (by omega) hi

theorem exact_residual : Chebyshev.psi (A:ℝ)-logSum Table.supplied=openError := by
  have low (q : ℕ) (p : 0<q) (u : q<R) :
      Table.supplied (R+q-1)=largeValue q-largeValue (q+1) := by
    rw [Table.identity _ (by dsimp [R] at *; omega),candidate,ite_eq_right (by omega : ¬R+q-1<R)]
    rw [show R+q-1-R+1=q by omega,show R+q-1-R+2=q+1 by omega]
  rw [residual_formula (fun _ h => high_weights h) low right_edge]
  have split (f : ℕ→ℝ) : (∑ j ∈ range 999999, f j)=
      (∑ j ∈ range 707106, f j)+∑ j ∈ range 292893, f (707106+j) := sum_range_add f 707106 292893
  rw [split]
  have gone : (∑ j ∈ range 292893,
      (discrepancy (707106+j+1):ℝ)*Real.log (707106+j+1:ℕ))=0 := by
    apply sum_eq_zero; intro j hj
    have m := tail_values (q:=707106+j+1) (by omega)
      (by have b := mem_range.mp hj; dsimp [R]; omega)
    have d : discrepancy (707106+j+1)=0 := sub_eq_zero.mpr m.symm
    rw [d,Int.cast_zero,zero_mul]
  rw [gone,add_zero]
  rfl

theorem anchor_of_residual (lo : -118588 ≤ openError) (hi : openError ≤ 44529) :
    |Chebyshev.psi (A:ℝ)-(A:ℝ)| ≤ 500000 := by
  have e := exact_residual
  have window := Table.supplied_window
  change |Chebyshev.psi (A:ℝ)-(1000000000000:ℝ)| ≤ 500000
  exact abs_le.mpr ⟨by linarith only [lo,e,window.1],by linarith only [hi,e,window.2]⟩

theorem first_cell_of_residual (a : -118588 ≤ openError) (b : openError ≤ 44529)
    {t : ℝ} (lo : 1000000000000 ≤ t) (hi : t ≤ 1000004194304) :
    -(0.80:ℝ) ≤ (t-Chebyshev.psi t)/Real.sqrt t ∧ (t-Chebyshev.psi t)/Real.sqrt t ≤ 0.81 :=
  ButheRow.Macrocell.buthe_of_anchor (anchor_of_residual a b) lo hi

end ButheAnchor.Seven
