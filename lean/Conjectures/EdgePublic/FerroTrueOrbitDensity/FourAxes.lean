import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourTilt

noncomputable section
namespace FTOD.Axis
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {l : ℕ} {B : Finset (X l)} {β h m d : ℝ}

lemma spinZ_norm (i : X l) : ‖spinZ i‖ ≤ 1/2 := by
  have he : (spinZ i)ᴴ * spinZ i = (1/4:ℝ) • (1 : SpinOp (X l)) := by
    rw [conjTranspose_eq_transpose_of_trivial,spinZ_transpose,spinZ,diagonal_mul_diagonal]
    simp only [spinValue_sq]
    rw [← diagonal_one,← diagonal_smul]
    congr 1
    funext i
    simp
  have hp := Matrix.l2_opNorm_conjTranspose_mul_self (spinZ i)
  rw [he,norm_smul,norm_one] at hp
  norm_num [Real.norm_eq_abs] at hp
  nlinarith

lemma az_norm (B : Finset (X l)) : ‖az B‖ ≤ 1/2 := by
  rw [az,blockZ,norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he := (norm_sum_le B spinZ).trans (sum_le_sum fun i _ => spinZ_norm i)
  rw [sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rcases (Nat.cast_nonneg (α:=ℝ) B.card).eq_or_lt with hn|hn
  · rw [← hn]; norm_num
  rw [inv_mul_cancel_left₀ hn.ne']

/-- The upper tests involve a single field and two bounded insertions. -/
def Upper (l : ℕ) (β h : ℝ) (A P : SpinOp (X l)) (q ε : ℝ) :=
  mean l β h (P * A * P) ≤ q * mean l β h (P^2) + ε

private lemma z_weight (B : Finset (X l)) (hm : 0 ≤ m) :
    (1 + az B + m • (1 : SpinOp (X l))).PosSemidef := by
  apply FSM.psd_of
  · rw [transpose_add,transpose_add,transpose_smul,transpose_one,az_sym]
  intro v
  rw [add_mulVec, add_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hv : 0 ≤ v ⬝ᵥ v := by simp [dotProduct,mul_self_nonneg,sum_nonneg]
  have he := (abs_le.mp (FSM.quad_le (az B) v)).1
  nlinarith [mul_le_mul_of_nonneg_right (az_norm B) hv]

def deviation (B : Finset (X l)) (m : ℝ) := az B - m • (1 : SpinOp (X l))

lemma deviation_sym (B : Finset (X l)) (m : ℝ) :
    (deviation B m).transpose = deviation B m := by
  rw [deviation,transpose_sub,transpose_smul,transpose_one,az_sym]

lemma deviation_mean (B : Finset (X l)) (hb : 0 < β) (h m : ℝ) :
    mean l β h (deviation B m ^ 2) =
      mean l β h (az B ^ 2) - 2*m*mean l β h (az B) + m^2 := by
  simp only [deviation,sq,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    mul_one, one_mul,mean_sub,mean_smul,mean_one _ hb]
  ring

lemma weighted_variance (B : Finset (X l)) (hb : 0 < β) (hm : 0 ≤ m) (h : ℝ) :
    mean l β h (deviation B m ^ 2) ≤
      mean l β h ((1 + az B) * az B * (1 + az B)) -
        m * mean l β h ((1 + az B)^2) - (1+m)^2 * (mean l β h (az B) - m) := by
  have hp := (z_weight B hm).conjTranspose_mul_mul_same (deviation B m)
  rw [conjTranspose_eq_transpose_of_trivial,deviation_sym] at hp
  have he := mean_psd hb hp h
  simp only [deviation,sq,sub_mul,mul_sub,mul_add,add_mul,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,mean_add,mean_sub,mean_smul,mean_one _ hb] at he ⊢
  linarith only [he]

lemma deviation_control (hb : 0 < β) (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hl : m-d^4 ≤ mean l β h (az B))
    (hu : Upper l β h (az B) (1 + az B) m (d^4)) :
    mean l β h (deviation B m ^ 2) ≤ 4*d^4 ∧
    |mean l β h (az B ^ 2) - m^2| ≤ 4*d^4 := by
  have hv := weighted_variance B hb hm h
  unfold Upper at hu
  have hw := mean_sq hb (deviation_sym B m) h
  rw [deviation_mean B hb] at hw
  have h₁ := mul_le_mul_of_nonneg_left hl (sq_nonneg (1+m))
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+m^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hl hm
  have hd := pow_nonneg (sq_nonneg d) 2
  have h₄ := mul_le_mul_of_nonneg_right (show (1+m)^2 ≤ 3 by nlinarith) (show 0 ≤ d^4 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right (show 1+m^2 ≤ 3 by nlinarith) (show 0 ≤ d^4 by positivity)
  have h₆ := mul_le_mul_of_nonneg_right hm' (show 0 ≤ d^4 by positivity)
  constructor
  · linarith only [hv,hu,h₁,h₄]
  rw [deviation_mean B hb] at hv
  exact abs_le.mpr ⟨by linarith only [hw,h₃,h₆,hd],by linarith only [hv,hu,h₂,h₅]⟩

lemma short_swap (B : Finset (X l)) (hb : 0 < β) (h : ℝ) :
    mean l β h (ax B ^ 2 * az B) - (B.card:ℝ)⁻¹ ≤ mean l β h (ax B * az B * ax B) := by
  have hu := (mean_abs hb (ax B * aj B) h).trans (le_trans (norm_mul_le _ _)
    (mul_le_mul (ax_norm B) (aj_norm B) (norm_nonneg _) (by norm_num)))
  have hx := (abs_le.mp hu).1
  have ht := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (B.card:ℝ)⁻¹)
  rw [Matrix.mul_assoc, sub_eq_iff_eq_add.mp (az_ax B), mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← pow_two, mean_add, mean_smul]
  linarith [show (0:ℝ) ≤ (B.card:ℝ)⁻¹ by positivity]

lemma ax_bound (B : Finset (X l)) (hb : 0 < β) (h : ℝ) :
    0 ≤ mean l β h (ax B ^ 2) ∧ mean l β h (ax B ^ 2) ≤ 1 := by
  refine ⟨mean_sq hb (ax_sym B) _, (le_abs_self _).trans ((mean_abs hb _ _).trans ?_)⟩
  exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ((ax_norm B).trans (by norm_num)))

lemma triple_lower (hb : 0 < β) (hd : 0 < d) (hn : (B.card:ℝ)⁻¹ ≤ d^2)
    (hv : mean l β h (deviation B m ^ 2) ≤ 4*d^4) :
    m * mean l β h (ax B ^ 2) - 4*d^2 ≤ mean l β h (ax B * az B * ax B) := by
  have hx : mean l β h ((ax B ^ 2)^2) ≤ 1 :=
    (le_abs_self _).trans ((mean_abs hb _ _).trans
      ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ((norm_pow_le _ _).trans
        (pow_le_one₀ (norm_nonneg _) ((ax_norm B).trans (by norm_num)))))))
  have hh := mean_CS hb (show (ax B ^ 2).transpose = ax B ^ 2 by rw [transpose_pow,ax_sym])
    (deviation_sym B m) h (show 0 < d^2 by positivity)
  unfold deviation at hh
  rw [mul_sub, Matrix.mul_smul,mul_one,mean_sub,mean_smul] at hh
  have hu : mean l β h (deviation B m ^ 2) / d^2 ≤ 4*d^2 := by
    rw [div_le_iff₀ (by positivity : 0 < d^2)]
    exact hv.trans_eq (by ring)
  unfold deviation at hu
  linarith only [hh, hu, mul_le_mul_of_nonneg_left hx (sq_nonneg d),
    short_swap B hb h, hn, sq_nonneg d]

lemma paired_upper
    (hp : Upper l β h (az B + d • ax B) (1 + ax B) (m+d^2) (d^4))
    (hn : Upper l β h (az B - d • ax B) (1 - ax B) (m+d^2) (d^4)) (hb : 0 < β) :
    mean l β h (az B) + mean l β h (ax B * az B * ax B) +
      2*d*mean l β h (ax B ^ 2) ≤ (m+d^2) * (1 + mean l β h (ax B ^ 2)) + d^4 := by
  unfold Upper at hp hn
  simp only [sq,sub_mul,mul_sub,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,mean_add,mean_sub,mean_smul,mean_one _ hb] at hp hn ⊢
  linarith only [hp,hn]

theorem aligned_estimate (hb : 0 < β) (hm : 0 ≤ m) (hm' : m ≤ 1/2)
    (hd : 0 < d) (hd' : d ≤ 1) (hN : (B.card:ℝ)⁻¹ ≤ d^2)
    (hl : m-d^4 ≤ mean l β h (az B))
    (hz : Upper l β h (az B) (1 + az B) m (d^4))
    (hp : Upper l β h (az B + d • ax B) (1 + ax B) (m+d^2) (d^4))
    (hn : Upper l β h (az B - d • ax B) (1 - ax B) (m+d^2) (d^4)) :
    |mean l β h (casimir B) - m^2| ≤ 12*d := by
  obtain ⟨hv,hs⟩ := deviation_control hb hm hm' hl hz
  have ht := triple_lower hb hd hN hv
  have hu := paired_upper hp hn hb
  obtain ⟨hx,hx'⟩ := ax_bound B hb h
  have ha : d^4 ≤ d^2 := pow_le_pow_of_le_one hd.le hd' (by norm_num)
  have he : mean l β h (ax B ^ 2) ≤ 4*d := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hl,ht,hu,ha,mul_le_mul_of_nonneg_left hx' (sq_nonneg d)]
  have hw : d^2 ≤ d := by nlinarith
  rw [casimir_mean]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2]⟩


section Dressing
open NormedSpace
variable {i j : X l}

private lemma offZX (hij : i ≠ j) : Commute (spinZ i) (spinX j) := by
  unfold Commute SemiconjBy
  ext a b
  rw [spinZ_mul,spinX_mul,spinZ,diagonal_apply,spinFlip_other hij]
  by_cases ha : b = spinFlip j a
  · simp [spinX,ha,mul_comm]
  simp [spinX,ha,Ne.symm ha]

private lemma offXX (i j : X l) : Commute (spinX i) (spinX j) := by
  unfold Commute SemiconjBy
  ext a b
  rw [spinX_mul,spinX_mul]
  simp only [spinX,spinFlip_comm j i]

private lemma offZZ (i j : X l) : Commute (spinZ i) (spinZ j) := by
  unfold Commute SemiconjBy
  simp only [spinZ,diagonal_mul_diagonal,mul_comm]

def slotTilt (k d : ℝ) (i : X l) := (k/2) • (spinZ i + d • spinX i)

private lemma tilt_off {i j : X l} (hij : i ≠ j) (k d : ℝ) :
    Commute (slotTilt k d i) (slotTilt k d j) := by
  have hZ := (offZZ i j).add_right ((offZX hij).smul_right d)
  have hX := (offZX (Ne.symm hij)).symm.add_right ((offXX i j).smul_right d)
  exact ((hZ.add_left (hX.smul_left d)).smul_left _).smul_right _

def localDress (k d : ℝ) (i : X l) :=
  exp (slotTilt k d i) * spinX i * exp (-slotTilt k d i)

private lemma localDress_norm (k : ℝ) (hd : |d| ≤ 1) (i : X l) :
    ‖localDress k d i‖ ≤ Real.exp |k| * (1/2) * Real.exp |k| := by
  have ht : ‖slotTilt k d i‖ ≤ |k| := by
    rw [slotTilt,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hu := norm_add_le (spinZ i) (d • spinX i)
    rw [norm_smul,Real.norm_eq_abs] at hu
    have hs := mul_le_mul hd (spinX_norm i) (norm_nonneg _) zero_le_one
    have hw : ‖spinZ i+d • spinX i‖ ≤ 1 := by linarith [spinZ_norm i]
    exact (mul_le_of_le_one_right (by positivity) hw).trans (by linarith [abs_nonneg k])
  have h₁ := (FSM.nexp_le _).trans (Real.exp_le_exp.mpr ht)
  have h₂ := (FSM.nexp_le _).trans (Real.exp_le_exp.mpr
    ((norm_neg _).le.trans ht))
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul h₁ (spinX_norm i) (norm_nonneg _) (Real.exp_pos _).le))
      h₂ (norm_nonneg _) (by positivity))

lemma dress_move (k d : ℝ) (hi : i ∈ B) :
    exp (∑ j ∈ B, slotTilt k d j) * spinX i =
      localDress k d i * exp (∑ j ∈ B, slotTilt k d j) := by
  let Q := slotTilt k d i
  let P := ∑ j ∈ B.erase i, slotTilt k d j
  have hc : Commute Q P := Commute.sum_right _ _ _ fun j hj =>
    tilt_off (Ne.symm (mem_erase.mp hj).1) _ _
  have he : Commute P (spinX i) := Commute.sum_left _ _ _ fun j hj =>
    ((offZX (mem_erase.mp hj).1).add_left ((offXX j i).smul_left d)).smul_left _
  have hx : exp (-Q) * exp Q = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl Q).neg_left, neg_add_cancel,exp_zero]
  rw [← add_sum_erase _ _ hi,Matrix.exp_add_of_commute _ _ hc, localDress]
  change exp Q * exp P * spinX i = exp Q * spinX i * exp (-Q) * (exp Q * exp P)
  rw [Matrix.mul_assoc, he.exp_left.eq,Matrix.mul_assoc (exp Q * spinX i),
    ← Matrix.mul_assoc (exp (-Q)), hx, one_mul, Matrix.mul_assoc]

def dress (B : Finset (X l)) (k d : ℝ) :=
  (B.card:ℝ)⁻¹ • ∑ i ∈ B, localDress k d i

def dressCost (k : ℝ) := Real.exp |k| * (1/2) * Real.exp |k|

lemma dress_bound (B : Finset (X l)) (k : ℝ) (hd : |d| ≤ 1) :
    ‖dress B k d‖ ≤ dressCost k := by
  rw [dress,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he := (norm_sum_le B _).trans (sum_le_sum fun i _ => localDress_norm k hd i)
  rw [sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rcases (Nat.cast_nonneg (α:=ℝ) B.card).eq_or_lt with hn|hn
  · rw [← hn]
    simp only [zero_mul,mul_zero]
    unfold dressCost
    positivity
  rw [inv_mul_cancel_left₀ hn.ne']
  exact le_rfl

lemma dressed_identity (B : Finset (X l)) (hp : 0 < (B.card:ℝ)) (k d : ℝ) :
    let E := exp ((k*(B.card:ℝ)/2) • (az B + d • ax B))
    E * ax B = dress B k d * E := by
  have he : (k*(B.card:ℝ)/2) • (az B + d • ax B) = ∑ i ∈ B, slotTilt k d i := by
    unfold az ax blockZ blockX slotTilt
    rw [smul_comm d,← smul_add,smul_smul,
      show k*(B.card:ℝ)/2 * (B.card:ℝ)⁻¹ = k/2 by field_simp,
      Finset.smul_sum,← sum_add_distrib, Finset.smul_sum]
  dsimp only
  rw [he,ax,blockX,dress,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul]
  exact congrArg ((B.card:ℝ)⁻¹ • ·) (sum_congr rfl fun _ hi => dress_move k d hi)

end Dressing
end FTOD.Axis
