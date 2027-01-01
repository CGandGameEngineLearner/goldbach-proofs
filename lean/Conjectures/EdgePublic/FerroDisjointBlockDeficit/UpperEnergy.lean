import Conjectures.EdgePublic.FerroDisjointBlockDeficit.UpperVector

noncomputable section
namespace FTOD.EndWindow.Upper
open Matrix Finset NormedSpace Pack Patch Axis
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {q : ℕ} {β s : ℝ}

def half (l : ℕ) (β : ℝ) := exp ((1/2:ℝ) • spinH l β)

def atten (B : Finset (X l)) (q : ℕ) (s m : ℝ) :=
  2*s*q*m^(2*(q-1))/B.card

def budget (B G : Finset (X l)) (β : ℝ) (q : ℕ) (s m : ℝ) :=
  Real.sqrt (part l β 0 * (Real.exp (2*s*G.card*((q:ℝ)-1)*m^(2*q)) *
    raw l β (atten B q s m) (quad B G) 0))

theorem budget_nn (B G : Finset (X l)) (β : ℝ) (q : ℕ) (s m : ℝ) :
    0 ≤ budget B G β q s m := Real.sqrt_nonneg _

theorem half_symm (l : ℕ) (β : ℝ) : (half l β)ᵀ = half l β := by
  rw [half,← Matrix.exp_transpose,Matrix.transpose_smul,heat_symmetric]

theorem half_sq (l : ℕ) (β : ℝ) : half l β * half l β = exp (spinH l β) := by
  simpa only [half,one_smul] using half_exp (spinH l β) 1

theorem half_energy (l : ℕ) (β : ℝ) : energy (half l β) = part l β 0 := by
  rw [energy,half_symm,half_sq,part_zero_trace]

theorem cell_sum (B G : Finset (X l)) :
    B.card • (∑ i : G, cell B G i) = quad B G := by
  have he := tileQ_sum B G (-1)
  simp only [tileQ_casimir,neg_neg,one_smul,← Finset.smul_sum] at he
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact he

theorem ideal_square (hG : Tiling B G) (q : ℕ) (s m : ℝ) :
    (ideal B G q s m)ᵀ * ideal B G q s m =
      exp ((-atten B q s m) • quad B G) := by
  have hs : (∑ i : G, cell B G i)ᵀ = ∑ i : G, cell B G i := by
    simp only [cell,Matrix.transpose_sum,casimir_transpose]
  have he : (B.card:ℝ) • (∑ i : G, cell B G i) = quad B G := by
    rw [Nat.cast_smul_eq_nsmul]
    exact cell_sum B G
  have hn := hG.block_pos
  rw [ideal,← Matrix.exp_transpose,Matrix.transpose_smul,hs,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,← he,smul_smul]
  congr 2
  unfold tilt atten
  field_simp
  ring

theorem energy_ideal (hG : Tiling B G) (β : ℝ) (q : ℕ) (s m : ℝ) :
    energy (ideal B G q s m * half l β) = raw l β (atten B q s m) (quad B G) 0 := by
  rw [energy,Matrix.transpose_mul,half_symm,← Matrix.mul_assoc,Matrix.mul_assoc (half l β),
    ideal_square hG,trace_mul_cycle,half_sq,raw,mul_zero,tilted_zero,trace_mul_comm]

theorem gram_le (X Y : M l) (hx : 0 < energy X) :
    trace (Xᵀ * Y)^2 ≤ energy X * energy Y := by
  have hc : trace (Yᵀ * X) = trace (Xᵀ * Y) := by
    rw [← trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose]
  let t := trace (Xᵀ * Y)
  have ht := energy_nn (energy X • Y - t • X)
  simp only [energy,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,
    smul_eq_mul,hc,t] at ht
  apply le_of_mul_le_mul_left _ hx
  unfold energy
  linarith only [ht]

theorem packet_energy (hG : Tiling B G) (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hq : 1 ≤ q) (m : ℝ) (A : Finset ↥G) (Y : M l) :
    energy (packetSum B G q s A * Y) ≤
    ((2*s)^A.card * Real.exp (G.card * liftCost q s m))^2 * energy (ideal B G q s m * Y) := by
  rw [energy_cols,energy_cols,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← op_col,← op_col]
  exact vector_bound hG _ hs hs' hq m A

theorem trace_packet (hG : Tiling B G) (hb : 0 < β)
    (hs : 0 ≤ s) (hs' : 2*s ≤ 1) (hq : 1 ≤ q) (m : ℝ) (A : Finset ↥G) (Y : M l) :
    |trace (exp (spinH l β) * Y * packetSum B G q s A)| ≤
      (2*s)^A.card * ‖Y‖ * budget B G β q s m := by
  let W := packetSum B G q s A
  have hX : 0 < energy (half l β) := (half_energy l β).trans_gt (part_zero l hb)
  have hg := gram_le (half l β) (Y * (W * half l β)) hX
  rw [half_symm,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    half_sq] at hg
  have hu := packet_energy hG hs hs' hq m A (half l β)
  rw [energy_ideal hG] at hu
  have hf := hg.trans (mul_le_mul_of_nonneg_left ((energy_le _ Y).trans
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) hX.le)
  rw [half_energy] at hf
  have hn := raw_pos hb (quad_transpose B G) (atten B q s m) 0
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (budget_nn _ _ _ _ _ _))
  rw [sq_abs]
  refine hf.trans_eq ?_
  unfold budget
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (mul_nonneg (part_zero l hb).le (mul_nonneg (Real.exp_pos _).le hn.le))]
  rw [mul_pow _ (Real.exp _),← Real.exp_nat_mul]
  unfold liftCost
  push_cast
  ring_nf

end FTOD.EndWindow.Upper
