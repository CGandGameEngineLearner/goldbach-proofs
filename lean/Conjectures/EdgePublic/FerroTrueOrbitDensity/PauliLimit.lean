import Conjectures.EdgePublic.FerroTrueOrbitDensity.PauliBound
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Short

noncomputable section
namespace FTOD.Scale

open Matrix Finset Filter
open scoped Classical Topology

variable (s : Scale) (W : ∀ n, Equiv.Perm (X (s.l n)) → ℝ)
    (hw : ∀ n, ∑ σ, |W n σ| * weight 0 σ ≤ 1)

private def scaled (j d e : ℕ) (n : ℕ) :=
  pauliSum (s.block n) (W n) j d / (s.size n)^e

include hw in
private theorem lower_degree (j d e : ℕ) (he : 2*j+d < e) :
    Tendsto (s.scaled W j d e) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => (2:ℝ)^j / s.size n ^ (e-(2*j+d))) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by omega : e-(2*j+d) ≠ 0)).comp s.size_grows).const_div_atTop _
  have hb (n : ℕ) : |s.scaled W j d e n| ≤ (2:ℝ)^j / s.size n ^ (e-(2*j+d)) := by
    have hp := s.pos n
    rw [scaled, abs_div, abs_of_pos (pow_pos hp e)]
    calc
      _ ≤ (2:ℝ)^j * s.size n^(2*j+d) / s.size n^e :=
        div_le_div_of_nonneg_right (pauli_sum_bound _ _ (hw n) _ _) (by positivity)
      _ = _ := by
        rw [div_eq_div_iff (pow_pos hp e).ne' (pow_pos hp (e-(2*j+d))).ne', mul_assoc, ← pow_add,
          Nat.add_sub_of_le he.le]
  have hn := hm.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn hm
    (fun n => (abs_le.mp (hb n)).1) (fun n => (abs_le.mp (hb n)).2)

private def below (j d i n : ℕ) : ℝ :=
  ((d+1).choose i : ℝ) *
    ((s.scaled W (j+1) i (2*j+d+2) n - s.scaled W j (i+2) (2*j+d+2) n) -
      s.scaled W j (i+1) (2*j+d+2) n)

include hw in
private theorem below_limit (j d : ℕ) :
    Tendsto (fun n => ∑ i ∈ range d, s.below W j d i n) atTop (𝓝 0) := by
  have hi (i : ℕ) (hi : i ∈ range d) :
      Tendsto (s.below W j d i) atTop (𝓝 0) := by
    have hlt := mem_range.mp hi
    have h₁ := s.lower_degree W hw (j+1) i (2*j+d+2) (by omega)
    have h₂ := s.lower_degree W hw j (i+2) (2*j+d+2) (by omega)
    have h₃ := s.lower_degree W hw j (i+1) (2*j+d+2) (by omega)
    unfold below
    simpa only [sub_zero,mul_zero] using
      (((h₁.sub h₂).sub h₃).const_mul ((d+1).choose i : ℝ))
  simpa only [sum_const_zero] using tendsto_finsetSum (range d) hi

private theorem scaled_expansion (j d n : ℕ) :
    ((d:ℝ)+1) * pauliMean (s.block n) (W n) (j+1) d -
        ((d:ℝ)+3) * pauliMean (s.block n) (W n) j (d+2) =
      ((d:ℝ)+1) * s.scaled W j (d+1) (2*j+d+2) n -
        ∑ i ∈ range d, s.below W j d i n := by
  have hh := congrArg (fun x : ℝ => x / s.size n^(2*j+d+2))
    (pauli_sum_eq (s.block n) (W n) j (d+1))
  have ha : 2 * pauliMean (s.block n) (W n) j (d+2) =
      ∑ i ∈ range (d+1), s.below W j d i n := by
    simp only [Finset.sum_div, mul_div_assoc, sub_div] at hh
    simpa only [pauliMean, scaled, below, size, add_assoc] using hh
  rw [sum_range_succ] at ha
  have hd : s.below W j d d n = ((d:ℝ)+1) *
      (pauliMean (s.block n) (W n) (j+1) d -
        pauliMean (s.block n) (W n) j (d+2) -
        s.scaled W j (d+1) (2*j+d+2) n) := by
    unfold below scaled pauliMean size
    rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
      show 2*(j+1)+d = 2*j+d+2 by omega, show 2*j+(d+2) = 2*j+d+2 by omega]
  rw [hd] at ha
  linarith only [ha]

include hw in
theorem pauli_turn (j d : ℕ) :
    Tendsto (fun n => ((d:ℝ)+1) * pauliMean (s.block n) (W n) (j+1) d -
      ((d:ℝ)+3) * pauliMean (s.block n) (W n) j (d+2)) atTop (𝓝 0) := by
  simp only [scaled_expansion]
  have h := ((s.lower_degree W hw j (d+1) (2*j+d+2) (by omega)).const_mul
    ((d:ℝ)+1)).sub (s.below_limit W hw j d)
  simpa only [mul_zero, sub_zero] using h

include hw in
theorem pauli_rotate_aux (q j : ℕ) :
    Tendsto (fun n => pauliMean (s.block n) (W n) (j+q) 0 -
      (2*(q:ℝ)+1) * pauliMean (s.block n) (W n) j (2*q)) atTop (𝓝 0) := by
  induction q generalizing j with
  | zero => simp
  | succ q ih =>
    have h := (ih (j+1)).add (s.pauli_turn W hw j (2*q))
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [show j+(q+1) = j+1+q by omega, show 2*(q+1) = 2*q+2 by omega]
    push_cast
    ring

include hw in
theorem pauli_rotate (q : ℕ) :
    Tendsto (fun n => pauliMean (s.block n) (W n) q 0 -
      (2*(q:ℝ)+1) * pauliMean (s.block n) (W n) 0 (2*q)) atTop (𝓝 0) := by
  simpa only [zero_add] using s.pauli_rotate_aux W hw q 0

end FTOD.Scale
