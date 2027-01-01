import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Operators
noncomputable section
namespace FTOD.CD
open Filter Matrix Axis Equiv Finset NormedSpace Two
open scoped Topology Classical
variable {l : ℕ} {β m : ℝ}

lemma reverse_T (ρ : Perm (X l)) : (FSM.T ρ)ᵀ = FSM.T ρ⁻¹ := by
  ext u v
  have he : u = v ∘ ρ ↔ v = u ∘ ρ.symm := by
    constructor
    · rintro rfl; ext x; simp
    · rintro rfl; ext x; simp
  simp [FSM.T,he]

theorem general_cs (hb : 0 < β) (ρ : Perm (X l))
    {D : SpinOp (X l)} (hD : Dᵀ = D) :
    (thermal l β (D * FSM.T ρ))^2 ≤ thermal l β (D^2) := by
  let z := thermal l β (D*FSM.T ρ)
  have hh := thermal_nonneg hb (FSM.psd_tm (D - z • FSM.T ρ))
  rw [transpose_sub,transpose_smul,hD,sub_mul,mul_sub,mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul] at hh
  have ht : (FSM.T ρ)ᵀ * FSM.T ρ = 1 := by rw [reverse_T,FSM.T_mul,inv_mul_cancel,unit_T]
  rw [ht] at hh
  simp only [thermal_sub,thermal_smul,thermal_one _ hb] at hh
  have he : thermal l β ((FSM.T ρ)ᵀ * D) = thermal l β (D * FSM.T ρ) := by
    rw [← heat_flip,transpose_mul,hD,transpose_transpose]
  rw [he] at hh
  unfold z at hh
  rw [sq D]
  linarith only [hh]

theorem word_bound (hb : 0 < β) (ρ : Perm (X l)) :
    |thermal l β (FSM.T ρ)| ≤ 1 := by
  have hh := general_cs hb ρ (transpose_one (n:=X l → Bool) (α:=ℝ))
  rw [one_mul,one_pow,thermal_one _ hb] at hh
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact hh) zero_le_one

lemma word_sum (hb : 0 < β) (ρ : Perm (X l)) :
    ∑ σ, |coeff β ρ σ| * weight 0 σ ≤ 1 := by
  refine le_trans ?_ ((le_abs_self _).trans (word_bound hb ρ))
  refine le_of_eq ?_
  have hh := twisted_sum β ρ 1
  rw [one_mul] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun σ _ => ?_
  have h : 0 ≤ coeff β ρ σ :=
    mul_nonneg (div_nonneg (FSM.ww_nonneg _ (by positivity) _) (part_zero _ hb).le) zero_le_one
  rw [abs_of_nonneg h,one_mul,weight_trace,zero_smul,exp_zero,one_mul]

variable (s : Scale)

theorem word_sphere (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ)
    (ρ : ∀ n, Perm (X (s.l n))) :
    Tendsto (fun n => thermal (s.l n) β (casimir (s.block n)^q * FSM.T (ρ n)) -
      m^(2*q) * thermal (s.l n) β (FSM.T (ρ n))) atTop (𝓝 0) := by
  have hl := s.centered_square_zero hb (mag_range hb hg).1 hs (s.tail hb hg) q
  have hu := hl.sqrt
  rw [Real.sqrt_zero] at hu
  refine squeeze_zero_norm (fun n => ?_) hu
  have hh := general_cs hb (ρ n) (s.centered_symm m q n)
  rw [Real.norm_eq_abs]
  have hi := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hh :
    |thermal (s.l n) β (s.centered m q n * FSM.T (ρ n))|^2 ≤ thermal (s.l n) β (s.centered m q n ^ 2))
  rw [Scale.centered,sub_mul, Matrix.smul_mul,one_mul,thermal_sub,thermal_smul] at hi
  exact hi

theorem word_az (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ)
    (ρ : ∀ n, Perm (X (s.l n))) :
    Tendsto (fun n => thermal (s.l n) β (az (s.block n)^(2*q) * FSM.T (ρ n)) -
      evenTerm m q * thermal (s.l n) β (FSM.T (ρ n))) atTop (𝓝 0) := by
  have hr := s.pauli_rotate (fun n => coeff β (ρ n)) (fun n => word_sum hb (ρ n)) q
  simp only [coeff_sphere,coeff_az] at hr
  have hh := ((word_sphere s hb hg hs q ρ).sub hr).div_const (2*(q:ℝ)+1)
  rw [sub_zero,zero_div] at hh
  refine hh.congr fun n => ?_
  unfold evenTerm
  field_simp
  ring

theorem word_mark (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ)
    (ρ : ∀ n, Perm (X (s.l n))) :
    Tendsto (fun n => thermal (s.l n) β (pol (s.block n) m q * FSM.T (ρ n)) -
      fee m q * thermal (s.l n) β (FSM.T (ρ n))) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · simp only [pol,fee,ite_eq_left hm,one_mul,sub_self]
    exact tendsto_const_nhds
  have hh := (word_az s hb hg hs (q+1) ρ).add
    ((word_az s hb hg hs q ρ).const_mul (m^2))
  rw [mul_zero,add_zero] at hh
  refine hh.congr fun n => ?_
  rw [pol_read _ _ hm,fee_sum hm]
  ring


end FTOD.CD
