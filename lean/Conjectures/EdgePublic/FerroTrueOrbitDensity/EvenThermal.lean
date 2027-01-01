import Conjectures.EdgePublic.FerroTrueOrbitDensity.PauliLimit

noncomputable section
namespace FTOD

open Matrix Finset Filter NormedSpace
open scoped Classical Topology

variable {l : ℕ} {β : ℝ}

def casimir {A : Type} [Fintype A] [DecidableEq A] (B : Finset A) : SpinOp A :=
  ((B.card : ℝ)^2)⁻¹ • spinK B

def thermal (l : ℕ) (β : ℝ) (D : SpinOp (X l)) : ℝ :=
  trace (D * exp (spinH l β)) / part l β 0

def markedCoeff (β : ℝ) (f : Equiv.Perm (X l) → ℝ) (σ : Equiv.Perm (X l)) :=
  FSM.ww (tau l) (β/2) σ / part l β 0 * f σ

def markedTrace (β : ℝ) (f : Equiv.Perm (X l) → ℝ) (D : SpinOp (X l)) : ℝ :=
  ∑ σ, markedCoeff β f σ * trace (D * FSM.T σ)

theorem markedCoeff_norm (hb : 0 < β) (f : Equiv.Perm (X l) → ℝ)
    (hf : ∀ σ, |f σ| ≤ 1) : ∑ σ, |markedCoeff β f σ| * weight 0 σ ≤ 1 := by
  refine le_trans ?_ (mass_sum l hb).le
  refine sum_le_sum fun σ _ => ?_
  have hp : 0 ≤ FSM.ww (tau l) (β/2) σ / part l β 0 :=
    div_nonneg (FSM.ww_nonneg _ (by positivity) _) (part_zero _ hb).le
  rw [markedCoeff, abs_mul, abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp (hf σ))
    (weight_pos 0 σ).le).trans_eq ?_
  unfold mass
  ring

theorem markedTrace_const (l : ℕ) (β : ℝ) (D : SpinOp (X l)) :
    markedTrace β (fun _ => 1) D = thermal l β D := by
  rw [markedTrace,thermal,spinH,FSM.trace_exp,Finset.sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold markedCoeff
  ring

theorem markedTrace_one (β : ℝ) (f : Equiv.Perm (X l) → ℝ) :
    markedTrace β f 1 = av l β f := by
  rw [markedTrace,av_eq]
  refine sum_congr rfl fun σ _ => ?_
  have hw := weight_trace 0 σ
  rw [zero_smul, exp_zero,one_mul] at hw
  rw [one_mul, ← hw,markedCoeff,mass]
  ring

theorem markedTrace_shift (β : ℝ) (f : Equiv.Perm (X l) → ℝ)
    (D : SpinOp (X l)) (t : ℝ) :
    markedTrace β f (D - t • (1 : SpinOp (X l))) =
      markedTrace β f D - t * av l β f := by
  rw [← markedTrace_one, markedTrace, markedTrace, markedTrace, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [sub_mul, Matrix.smul_mul, trace_sub,trace_smul,smul_eq_mul]
  ring

theorem pauli_casimir (B : Finset (X l)) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) (q : ℕ) :
    pauliMean B (markedCoeff β f) q 0 = markedTrace β f (casimir B ^ q) := by
  rw [pauliMean, pauliSum, Nat.add_zero (2*q), Finset.sum_div, markedTrace]
  refine sum_congr rfl fun σ _ => ?_
  rw [pauliRaw, pow_zero, one_mul, trace_mul_comm, casimir, smul_pow,
    Matrix.smul_mul, trace_smul, smul_eq_mul,inv_pow, ← pow_mul]
  ring

theorem pauli_coordinate (B : Finset (X l)) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) (d : ℕ) :
    pauliMean B (markedCoeff β f) 0 d =
      ∑ w, law l β w * (f w.1 * meanSpin B w ^ d) := by
  rw [pauliMean,pauliSum,Nat.mul_zero,Nat.zero_add,Finset.sum_div,Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [pauli_zero,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp only [meanSpin,law,markedCoeff,div_pow]
  split <;> ring

def liveMark (B : Finset (X l)) (k : ℕ) (σ : Equiv.Perm (X l)) : ℝ :=
  (∑ x ∈ B, if Alive σ x k then (1:ℝ) else 0) / B.card

theorem liveMark_bound (B : Finset (X l)) (k : ℕ) (σ : Equiv.Perm (X l)) :
    |liveMark B k σ| ≤ 1 := by
  rw [liveMark, sum_boole,abs_div,Nat.abs_cast,Nat.abs_cast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem av_liveMark (B : Finset (X l)) (hB : 0 < (B.card : ℝ)) (k : ℕ) :
    av l β (liveMark B k) = longProb l β k := by
  have he : liveMark B k = (fun σ => (B.card:ℝ)⁻¹ *
      ∑ x ∈ B, if Alive σ x k then (1:ℝ) else 0) := by
    funext σ
    rw [liveMark,div_eq_inv_mul]
  rw [he,av_mul,av_sum l β B (fun x σ => if Alive σ x k then 1 else 0)]
  simp only [av_alive,sum_const,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hB.ne',one_mul]

namespace Scale

variable (s : Scale) {m p : ℝ}

def sphere (β : ℝ) (q n : ℕ) : ℝ :=
  thermal (s.l n) β (casimir (s.block n) ^ q)

def coord (β : ℝ) (q n : ℕ) : ℝ :=
  s.expect β n (fun w => meanSpin (s.block n) w ^ (2*q))

def centered (m : ℝ) (q n : ℕ) : SpinOp (X (s.l n)) :=
  casimir (s.block n) ^ q - m^(2*q) • (1 : SpinOp (X (s.l n)))

def ClockLimit (β m : ℝ) (k q : ℕ) : Prop :=
  Tendsto (fun n => markedTrace β (liveMark (s.block n) k) (s.centered m q n))
    atTop (𝓝 0)

theorem rotate_marked (hb : 0 < β) (f : ∀ n, Equiv.Perm (X (s.l n)) → ℝ)
    (hf : ∀ n σ, |f n σ| ≤ 1) (q : ℕ) :
    Tendsto (fun n => markedTrace β (f n) (casimir (s.block n) ^ q) -
      (2*(q:ℝ)+1) * s.expect β n
        (fun w => f n w.1 * meanSpin (s.block n) w ^ (2*q))) atTop (𝓝 0) := by
  simpa only [pauli_casimir,pauli_coordinate,expect] using
    s.pauli_rotate (fun n => markedCoeff β (f n))
      (fun n => markedCoeff_norm hb _ (hf n)) q

theorem rotate_unmarked (hb : 0 < β) (q : ℕ) :
    Tendsto (fun n => s.sphere β q n - (2*(q:ℝ)+1) * s.coord β q n) atTop (𝓝 0) := by
  simpa only [markedTrace_const,one_mul,sphere,coord] using
    s.rotate_marked hb (fun _ _ => 1) (by intros; norm_num) q

theorem mixed_of_clock (hb : 0 < β) (k q : ℕ)
    (hp : Tendsto (fun n => longProb (s.l n) β k) atTop (𝓝 p))
    (hc : s.ClockLimit β m k q) : s.MixedLimit β m p k q := by
  have hr := s.rotate_marked hb (fun n => liveMark (s.block n) k)
    (fun _ => liveMark_bound _ _) q
  have hu := (hc.add (hp.const_mul (m^(2*q)))).sub hr
  rw [zero_add,sub_zero,mul_comm (m^(2*q))] at hu
  unfold MixedLimit
  refine (hu.div_const (2*(q:ℝ)+1)).congr fun n => ?_
  rw [centered,markedTrace_shift, av_liveMark _ (s.pos n),sub_add_cancel, sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (by positivity)

end Scale
end FTOD

end

noncomputable section
namespace FTOD
open Matrix Finset Filter NormedSpace
open scoped Classical Topology

variable {l : ℕ} {β m : ℝ}

theorem casimir_pos (B : Finset (X l)) : (casimir B).PosSemidef :=
  (spinK_pos B).smul (by positivity)

theorem casimir_transpose (B : Finset (X l)) : (casimir B)ᵀ = casimir B := by
  rw [casimir,transpose_smul,spinK_transpose]

theorem heat_symmetric (l : ℕ) (β : ℝ) : (spinH l β)ᵀ = spinH l β := by
  have ht (e) : (FSM.T (tau l e))ᵀ = FSM.T (tau l e) :=
    FSM.T_transpose (Equiv.swap_mul_self _ _)
  simp only [spinH, transpose_smul, transpose_sum, ht]

theorem heat_pos (l : ℕ) (β : ℝ) : (exp (spinH l β)).PosSemidef := by
  let D := (1/2 : ℝ) • spinH l β
  have he : exp (spinH l β) = (exp D)ᵀ * exp D := by
    have hd : Dᵀ = D := by unfold D; rw [transpose_smul,heat_symmetric]
    have hs : D+D = spinH l β := by
      unfold D
      rw [← add_smul]
      norm_num
    rw [← Matrix.exp_transpose,hd,← Matrix.exp_add_of_commute _ _ (Commute.refl D),hs]
  rw [he]
  exact FSM.psd_tm _

theorem thermal_nonneg (hb : 0 < β) {D : SpinOp (X l)} (h : D.PosSemidef) :
    0 ≤ thermal l β D :=
  div_nonneg (FSM.trace_psd_mul h (heat_pos l β)) (part_zero l hb).le

theorem thermal_sub (l : ℕ) (β : ℝ) (P Q : SpinOp (X l)) :
    thermal l β (P-Q) = thermal l β P - thermal l β Q := by
  rw [thermal,thermal,thermal,sub_mul,trace_sub,sub_div]

theorem thermal_smul (l : ℕ) (β a : ℝ) (P : SpinOp (X l)) :
    thermal l β (a • P) = a * thermal l β P := by
  rw [thermal,thermal,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc]

theorem thermal_one (l : ℕ) (hb : 0 < β) : thermal l β 1 = 1 := by
  rw [thermal, one_mul, ← part_zero_trace, div_self (part_zero l hb).ne']

private theorem two_shifts (l : ℕ) (β : ℝ) (D : SpinOp (X l)) (q j : ℕ) (t : ℝ) :
    thermal l β ((D^j - t • (1 : SpinOp (X l))) * D^q * (D^j - t • (1 : SpinOp (X l)))) =
      thermal l β (D^(q+2*j)) - 2*t*thermal l β (D^(q+j)) + t^2*thermal l β (D^q) := by
  rw [mul_sub,sub_mul,sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    one_mul,mul_one,Matrix.smul_mul,← pow_add,← pow_add,← pow_add,
    show j+q+j = q+2*j by omega, Nat.add_comm j q]
  simp only [thermal_sub,thermal_smul]
  ring

namespace Scale

variable (s : Scale)

theorem sphere_zero (hb : 0 < β) (n : ℕ) : s.sphere β 0 n = 1 := by
  rw [sphere,pow_zero,thermal_one _ hb]

theorem sphere_nonneg (hb : 0 < β) (q n : ℕ) : 0 ≤ s.sphere β q n :=
  thermal_nonneg hb ((casimir_pos _).pow _)

theorem sphere_one (β : ℝ) (n : ℕ) : s.sphere β 1 n =
    3 * s.expect β n (fun w => meanSpin (s.block n) w ^ 2) := by
  rw [sphere,pow_one,casimir,thermal_smul,expect,second_spin,div_eq_inv_mul]
  rfl

/-- Positivity of the thermal trace is used after averaging over all words. -/
theorem sphere_shift_nonneg (hb : 0 < β) (q j n : ℕ) (t : ℝ) :
    0 ≤ s.sphere β (q+2*j) n - 2*t*s.sphere β (q+j) n + t^2*s.sphere β q n := by
  let D := casimir (s.block n)
  let T := D ^ j - t • (1 : SpinOp (X (s.l n)))
  have ht : Tᴴ = T := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [T,D,transpose_sub,transpose_pow,casimir_transpose,transpose_smul,transpose_one]
  have hw := ((casimir_pos (s.block n)).pow q).conjTranspose_mul_mul_same T
  rw [ht] at hw
  have hz := thermal_nonneg hb hw
  rw [show T = D^j - t • (1 : SpinOp (X (s.l n))) from rfl] at hz
  rw [two_shifts] at hz
  exact hz

theorem sphere_square (hb : 0 < β) (q n : ℕ) :
    (s.sphere β q n)^2 ≤ s.sphere β (2*q) n := by
  have h := s.sphere_shift_nonneg hb 0 q n (s.sphere β q n)
  rw [Nat.zero_add,Nat.zero_add,s.sphere_zero hb] at h
  linarith only [h]

theorem sphere_dyadic (hb : 0 < β) (q j n : ℕ) :
    (s.sphere β q n)^(2^j) ≤ s.sphere β (q*2^j) n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ← Nat.mul_assoc, Nat.mul_comm (q*(2^j)) 2]
    exact (pow_le_pow_left₀ (pow_nonneg (s.sphere_nonneg hb q n) _) ih 2).trans
      (s.sphere_square hb _ _)

theorem sphere_step (hb : 0 < β) (q n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a^q * (s.sphere β 1 n - a) ≤ s.sphere β (q+1) n - a*s.sphere β q n := by
  induction q with
  | zero => simp [s.sphere_zero hb]
  | succ q ih =>
    have hs := s.sphere_shift_nonneg hb q 1 n a
    rw [Nat.mul_one] at hs
    rw [pow_succ',mul_assoc]
    linarith only [hs, mul_le_mul_of_nonneg_left ih ha]

theorem sphere_tangent (hb : 0 < β) (q n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a^(q+1) + ((q:ℝ)+1) * a^q * (s.sphere β 1 n - a) ≤ s.sphere β (q+1) n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he := s.sphere_step hb (q+1) n ha
    rw [pow_succ' a (q+1), pow_succ' a q]
    rw [pow_succ' a q] at he ih
    push_cast
    linarith only [he, mul_le_mul_of_nonneg_left ih ha]

theorem centered_square (hb : 0 < β) (m : ℝ) (q n : ℕ) :
    thermal (s.l n) β (s.centered m q n ^ 2) =
      s.sphere β (2*q) n - 2*m^(2*q)*s.sphere β q n + (m^(2*q))^2 := by
  have h := two_shifts (s.l n) β (casimir (s.block n)) 0 q (m^(2*q))
  simp only [Nat.zero_add,pow_zero,mul_one,thermal_one _ hb] at h
  rw [pow_two]
  exact h

end Scale
end FTOD

end
