import Conjectures.EdgePublic.FerroTwoRootClustering.PolBase

noncomputable section
namespace FTOD.Two
open Filter Matrix Axis Equiv Finset NormedSpace
open scoped Topology Classical
variable {l : ℕ} {β : ℝ}

lemma heat_add (l : ℕ) (β : ℝ) (D E : SpinOp (X l)) :
    thermal l β (D + E) = thermal l β D + thermal l β E := by
  rw [thermal,thermal,thermal,add_mul,trace_add,add_div]

lemma heat_flip (l : ℕ) (β : ℝ) (D : SpinOp (X l)) :
    thermal l β Dᵀ = thermal l β D := by
  rw [thermal,thermal,← trace_transpose (Dᵀ * _),transpose_mul,transpose_transpose,
    ← Matrix.exp_transpose,heat_symmetric,trace_mul_comm]

lemma unit_T (l : ℕ) : FSM.T (1 : Perm (X l)) = 1 := by
  ext u v
  simp [FSM.T,Matrix.one_apply,eq_comm]

theorem twist_cs (hb : 0 < β) {ρ : Perm (X l)} (hρ : ρ * ρ = 1)
    {D : SpinOp (X l)} (hD : Dᵀ = D) :
    (thermal l β (D * FSM.T ρ))^2 ≤ thermal l β (D^2) := by
  let z := thermal l β (D*FSM.T ρ)
  have hh := thermal_nonneg hb (FSM.psd_tm (D - z • FSM.T ρ))
  rw [transpose_sub,transpose_smul,hD,FSM.T_transpose hρ,sub_mul,mul_sub,mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,FSM.T_mul,hρ,unit_T] at hh
  simp only [thermal_sub,thermal_smul,thermal_one _ hb] at hh
  have he : thermal l β (FSM.T ρ * D) = thermal l β (D * FSM.T ρ) := by
    rw [← heat_flip,transpose_mul,hD,FSM.T_transpose hρ]
  rw [he] at hh
  unfold z at hh
  rw [sq D]
  linarith only [hh]

theorem twist_bound (hb : 0 < β) {ρ : Perm (X l)} (hρ : ρ * ρ = 1) :
    |thermal l β (FSM.T ρ)| ≤ 1 := by
  have hh := twist_cs hb hρ (transpose_one (n:=X l → Bool) (α:=ℝ))
  rw [one_mul,one_pow,thermal_one _ hb] at hh
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact hh) zero_le_one

def coeff (β : ℝ) (ρ σ : Perm (X l)) :=
  markedCoeff β (fun _ => 1) (ρ⁻¹ * σ)

lemma twisted_sum (β : ℝ) (ρ : Perm (X l)) (D : SpinOp (X l)) :
    ∑ σ, coeff β ρ σ * trace (D * FSM.T σ) = thermal l β (D * FSM.T ρ) := by
  rw [← markedTrace_const,markedTrace]
  exact (Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ (fun σ => by
    simp only [coeff,Equiv.coe_mulLeft,inv_mul_cancel_left,Matrix.mul_assoc,FSM.T_mul])).symm

lemma coeff_sum (hb : 0 < β) {ρ : Perm (X l)} (hρ : ρ * ρ = 1) :
    ∑ σ, |coeff β ρ σ| * weight 0 σ ≤ 1 := by
  refine le_trans ?_ ((le_abs_self _).trans (twist_bound hb hρ))
  refine le_of_eq ?_
  have hh := twisted_sum β ρ 1
  rw [one_mul] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun σ _ => ?_
  have h : 0 ≤ coeff β ρ σ :=
    mul_nonneg (div_nonneg (FSM.ww_nonneg _ (by positivity) _) (part_zero _ hb).le) zero_le_one
  rw [abs_of_nonneg h,one_mul,weight_trace,zero_smul,exp_zero,one_mul]

lemma coeff_sphere (B : Finset (X l)) (β : ℝ) (ρ : Perm (X l)) (q : ℕ) :
    pauliMean B (coeff β ρ) q 0 = thermal l β (casimir B^q * FSM.T ρ) := by
  rw [pauliMean, pauliSum, Nat.add_zero (2*q), Finset.sum_div, ← twisted_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [pauliRaw, pow_zero, one_mul, trace_mul_comm, casimir, smul_pow,
    Matrix.smul_mul, trace_smul, smul_eq_mul,inv_pow, ← pow_mul]
  ring

lemma coeff_az (B : Finset (X l)) (β : ℝ) (ρ : Perm (X l)) (d : ℕ) :
    pauliMean B (coeff β ρ) 0 d = thermal l β (az B^d * FSM.T ρ) := by
  rw [pauliMean, pauliSum, Nat.mul_zero, Nat.zero_add, Finset.sum_div, ← twisted_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [pauliRaw, pow_zero, mul_one, az, smul_pow, Matrix.smul_mul, trace_smul,
    smul_eq_mul,inv_pow]
  ring

end FTOD.Two
