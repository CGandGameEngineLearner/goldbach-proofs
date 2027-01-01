import Conjectures.EdgePublic.FerroTwoRootClustering.PolPauli

noncomputable section
namespace FTOD.Two
open Filter Matrix Axis Equiv
open scoped Topology Classical
variable {l : ℕ} {β m : ℝ}

private lemma pol_expand (B : Finset (X l)) (hm : m ≠ 0) (q : ℕ) :
    pol B m q = az B^(2*(q+1)) + (2*m) • az B^(2*q+1) + m^2 • az B^(2*q) := by
  rw [pol,ite_eq_right hm,sq (_ + _),add_mul,mul_add,mul_add]
  simp only [mul_add,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,smul_smul]
  rw [pow_add _ (2*q) 2,pow_two (az B),pow_succ _ (2*q),
    two_mul m,add_smul,pow_two m]
  abel

private theorem odd_heat (B : Finset (X l)) (β : ℝ) (q : ℕ) :
    thermal l β (az B^(2*q+1)) = 0 := by
  simpa only [unit_T,mul_one] using odd_thermal B β 1 q

theorem pol_read (B : Finset (X l)) (β : ℝ) (hm : m ≠ 0) (q : ℕ) (ρ : Perm (X l)) :
    thermal l β (pol B m q * FSM.T ρ) = thermal l β (az B^(2*(q+1)) * FSM.T ρ) +
      m^2 * thermal l β (az B^(2*q) * FSM.T ρ) := by
  rw [pol_expand B hm,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,heat_add,heat_add,
    thermal_smul,thermal_smul,odd_thermal,mul_zero,add_zero]

theorem pol_spin (B : Finset (X l)) (β : ℝ) (hm : m ≠ 0) (q : ℕ) :
    thermal l β (pol B m q * az B) = (2*m) * thermal l β (az B^(2*(q+1))) := by
  rw [pol_expand B hm, add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    ← pow_succ, ← pow_succ,← pow_succ, heat_add,heat_add,thermal_smul,thermal_smul,
    odd_heat,odd_heat,mul_zero,zero_add,add_zero,show 2*q+1+1=2*(q+1) by omega]

theorem fee_sum (hm : m ≠ 0) (q : ℕ) :
    fee m q = evenTerm m (q+1) + m^2*evenTerm m q := by
  rw [fee,ite_eq_right hm,evenTerm,evenTerm,show 2*(q+1)=2*q+2 by omega]
  congr 2
  push_cast
  ring

theorem fee_picked (hm : m ≠ 0) (q : ℕ) :
    fee m q * picked m q = 2*m*evenTerm m (q+1) := by
  rw [fee_sum hm,evenTerm,evenTerm,picked,show 2*(q+1)=2*q+2 by omega,pow_add m _ 2]
  push_cast
  field_simp
  ring

variable (s : Scale)
theorem pol_mass (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ) :
    Tendsto (fun n => thermal (s.l n) β (pol (s.block n) m q)) atTop (𝓝 (fee m q)) := by
  by_cases hm : m = 0
  · simp only [pol,ite_eq_left hm,thermal_one _ hb,fee]
    exact tendsto_const_nhds
  rw [fee_sum hm]
  refine ((plain_az s hb hg hs (q+1)).add
    ((plain_az s hb hg hs q).const_mul (m^2))).congr fun n => ?_
  simpa only [unit_T,mul_one] using (pol_read (s.block n) β hm q 1).symm

theorem pol_z (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ) :
    Tendsto (fun n => thermal (s.l n) β (pol (s.block n) m q * az (s.block n)))
      atTop (𝓝 (fee m q * picked m q)) := by
  by_cases hm : m = 0
  · have hh (n : ℕ) : thermal (s.l n) β (az (s.block n)) = 0 := by
      simpa using odd_heat (s.block n) β 0
    simp only [hm,pol,ite_true,one_mul,hh,picked,zero_mul,zero_div,mul_zero]
    exact tendsto_const_nhds
  rw [fee_picked hm]
  simp only [pol_spin _ β hm]
  exact (plain_az s hb hg hs (q+1)).const_mul _

theorem pol_mark (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m) (q : ℕ)
    (i j : ∀ n, X (s.l n)) :
    Tendsto (fun n => thermal (s.l n) β (pol (s.block n) m q * FSM.T (swap (i n) (j n))) -
      fee m q * thermal (s.l n) β (FSM.T (swap (i n) (j n)))) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · simp only [pol,fee,ite_eq_left hm,one_mul,sub_self]
    exact tendsto_const_nhds
  let ρ := fun n => swap (i n) (j n)
  have hρ (n) : ρ n * ρ n = 1 := swap_mul_self _ _
  have hh := (marked_az s hb hg hs (q+1) ρ hρ).add
    ((marked_az s hb hg hs q ρ hρ).const_mul (m^2))
  rw [mul_zero,add_zero] at hh
  refine hh.congr fun n => ?_
  rw [pol_read _ _ hm,fee_sum hm]
  unfold ρ
  ring

end FTOD.Two
