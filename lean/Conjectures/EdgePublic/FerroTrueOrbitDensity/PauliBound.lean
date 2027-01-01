import Conjectures.EdgePublic.FerroTrueOrbitDensity.Scale
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinSwap

noncomputable section

namespace FTOD
open Matrix Finset
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

/-- In real coordinates the two ladder operators are X plus or minus J. -/
def asc (B : Finset A) := blockX B + blockJ B
def dsc (B : Finset A) := blockX B - blockJ B

private theorem local_raise (i j : A) :
    (spinX i + spinJ i) * spinZ j - spinZ j * (spinX i + spinJ i) =
    if i = j then -(spinX j + spinJ j) else 0 := by
  ext u v
  rw [Matrix.sub_apply, spinZ, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, Matrix.neg_apply]
    by_cases e : v = spinFlip i u
    · subst v
      simp only [Matrix.add_apply,spinX,spinJ,ite_true,spinFlip_self,spinValue_not]
      nlinarith only [spinValue_sq (u i)]
    simp [spinX,spinJ,e]
  rw [ite_eq_right h, Matrix.zero_apply]
  by_cases e : v = spinFlip i u
  · subst v
    rw [spinFlip_other (Ne.symm h), mul_comm]
    exact sub_self _
  simp [spinX,spinJ,e]

private theorem local_cross (i j : A) :
    spinX i * spinJ j - spinJ j * spinX i = if i = j then -spinZ j else 0 := by
  ext u v
  rw [Matrix.sub_apply,spinX_mul,spinJ_mul]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, Matrix.neg_apply, spinZ, diagonal_apply]
    by_cases e : v = u
    · subst v
      simp only [spinX,spinJ,ite_true,spinFlip_self,spinFlip_twice,spinValue_not]
      ring
    simp [spinX,spinJ,spinFlip_twice,e,Ne.symm e]
  rw [ite_eq_right h, Matrix.zero_apply]
  simp only [spinJ,spinX,spinFlip_other (Ne.symm h),spinFlip_comm j i]
  split <;> ring

private theorem local_sum_comm (P Q R : A → SpinOp A) (B : Finset A)
    (hp : ∀ i j, P i * Q j - Q j * P i = if i = j then -R j else 0) :
    (∑ i ∈ B, P i) * (∑ j ∈ B, Q j) - (∑ j ∈ B, Q j) * (∑ i ∈ B, P i) =
      -∑ j ∈ B, R j := by
  rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  simp only [hp, sum_ite_eq', ite_eq_left hj]

theorem asc_comm (B : Finset A) :
    asc B * blockZ B - blockZ B * asc B = -asc B := by
  simpa only [asc,blockX,blockJ,blockZ,sum_add_distrib] using
    local_sum_comm (fun i => spinX i + spinJ i) spinZ (fun i => spinX i + spinJ i)
      B local_raise

theorem dsc_asc (B : Finset A) :
    dsc B * asc B = spinK B - (blockZ B)^2 - blockZ B := by
  have he : blockX B * blockJ B - blockJ B * blockX B = -blockZ B :=
    local_sum_comm spinX spinJ spinZ B local_cross
  rw [dsc,asc,spinK,sub_mul,mul_add,mul_add,pow_two (blockX B),pow_two (blockJ B)]
  rw [sub_eq_iff_eq_add.mp he]
  abel

private theorem global_asc_dsc (B : Finset A) :
    asc univ * dsc B - dsc B * asc univ = blockZ B + blockZ B := by
  have hx : Commute (blockX (univ : Finset A)) (blockX B) := by
    unfold blockX
    refine Commute.sum_right _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
    unfold Commute SemiconjBy
    ext u v
    simp only [spinX_mul,spinX,spinFlip_comm j i]
  have hj : Commute (blockJ (univ : Finset A)) (blockJ B) := by
    unfold blockJ
    refine Commute.sum_right _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
    by_cases h : j = i
    · rw [h]; exact Commute.refl _
    unfold Commute SemiconjBy
    ext u v
    simp only [spinJ_mul, spinJ, spinFlip_comm j i,spinFlip_other h,spinFlip_other (Ne.symm h)]
    split <;> ring
  rw [asc,dsc,add_mul,mul_sub,mul_sub,sub_mul,mul_add,mul_add,hx.eq,hj.eq,
    sub_eq_iff_eq_add.mp (totalX_comm_J B),sub_eq_iff_eq_add.mp (totalJ_comm_X B)]
  abel

private theorem global_asc_comm (B : Finset A) :
    asc univ * blockZ B - blockZ B * asc univ = -asc B := by
  rw [asc,asc,add_mul,mul_add,sub_eq_iff_eq_add.mp (totalX_comm_Z B),
    sub_eq_iff_eq_add.mp (totalJ_comm_Z B)]
  abel

private theorem asc_shift (B : Finset A) (n : ℕ) :
    asc univ * blockZ B ^ n - blockZ B ^ n * asc univ =
      -(asc B * ((blockZ B + 1)^n - blockZ B ^ n)) := by
  have hout : Commute (asc univ - asc B) (blockZ B) := by
    unfold Commute SemiconjBy
    rw [sub_mul,mul_sub,sub_eq_iff_eq_add.mp (global_asc_comm B),
      sub_eq_iff_eq_add.mp (asc_comm B)]
    abel
  have hshift : SemiconjBy (asc B) (blockZ B + 1) (blockZ B) := by
    unfold SemiconjBy
    rw [mul_add,mul_one,sub_eq_iff_eq_add.mp (asc_comm B)]
    abel
  have he := (hout.pow_right n).eq
  rw [sub_mul,mul_sub] at he
  rw [mul_sub,(hshift.pow_right n).eq]
  rw [sub_eq_iff_eq_add.mp he]
  abel

/-- The commutator gives an exact finite difference, so no bound on
arbitrary Pauli words is needed for this rotation identity. -/
theorem spin_difference (B : Finset A) (D : SpinOp A)
    (hd : Commute D (asc univ)) (n : ℕ) :
    2 * trace (blockZ B ^ (n+1) * D) =
      trace ((spinK B - blockZ B ^ 2 - blockZ B) *
        ((blockZ B + 1)^n - blockZ B ^ n) * D) := by
  have he := trace_spin_derivation hd (dsc B) (blockZ B ^ n)
  rw [global_asc_dsc, asc_shift, mul_neg, ← Matrix.mul_assoc (dsc B), dsc_asc,
    neg_mul, trace_neg, add_mul, add_mul, trace_add, ← pow_succ'] at he
  linarith only [he]

private theorem spin_difference_poly (M : SpinOp A) (n : ℕ) :
    (M + 1)^n - M^n = ∑ i ∈ range n, (n.choose i : ℝ) • M^i := by
  rw [(Commute.one_right M).add_pow, sum_range_succ, Nat.choose_self]
  simp only [one_pow,mul_one,Nat.cast_one,add_sub_cancel_right,Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul']

/-- A single permutation trace, without normalization. -/
def pauliRaw (B : Finset A) (σ : Equiv.Perm A) (j d : ℕ) : ℝ :=
  trace (blockZ B ^ d * FSM.T σ * spinK B ^ j)

private theorem pauli_step_trace (B : Finset A) (σ : Equiv.Perm A) (j i : ℕ) :
    trace ((spinK B - blockZ B ^ 2 - blockZ B) * blockZ B ^ i *
        (FSM.T σ * spinK B ^ j)) =
      pauliRaw B σ (j+1) i - pauliRaw B σ j (i+2) - pauliRaw B σ j (i+1) := by
  have he : trace (spinK B * blockZ B ^ i * (FSM.T σ * spinK B ^ j)) =
      pauliRaw B σ (j+1) i := by
    rw [Matrix.mul_assoc (spinK B),trace_mul_comm (spinK B),pauliRaw,pow_succ]
    simp only [Matrix.mul_assoc]
  rw [sub_mul,sub_mul,sub_mul,sub_mul,trace_sub,trace_sub,he,
    ← pow_add, Nat.add_comm 2 i, ← pow_succ']
  simp only [pauliRaw, Matrix.mul_assoc]

theorem pauli_raw_eq (B : Finset A) (σ : Equiv.Perm A) (j n : ℕ) :
    2 * pauliRaw B σ j (n+1) =
      ∑ i ∈ range n, (n.choose i : ℝ) *
        (pauliRaw B σ (j+1) i - pauliRaw B σ j (i+2) - pauliRaw B σ j (i+1)) := by
  have hd : Commute (FSM.T σ * spinK B ^ j) (asc univ) :=
    ((commute_totalX σ).add_right (commute_totalJ σ)).mul_left
      (((spinK_commute_totalX B).add_right (spinK_commute_totalJ B)).pow_left j)
  have he := spin_difference B _ hd n
  rw [spin_difference_poly] at he
  simp only [mul_sum, sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum,
    trace_smul, smul_eq_mul, pauli_step_trace] at he
  unfold pauliRaw at *
  simpa only [Matrix.mul_assoc] using he

end FTOD

end

noncomputable section
namespace FTOD
open Matrix Finset
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

theorem pauli_zero (B : Finset A) (σ : Equiv.Perm A) (d : ℕ) :
    pauliRaw B σ 0 d =
      ∑ u : A → Bool, if u ∘ σ = u then (∑ i ∈ B, spinValue (u i))^d else 0 := by
  rw [pauliRaw,pow_zero,mul_one,FSM.trace_MT,blockZ_diag,Matrix.diagonal_pow]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.diagonal_apply]
  by_cases h : u ∘ σ = u
  · simp [h]
  rw [ite_eq_right h,ite_eq_right h]

private theorem pauli_zero_bound (B : Finset A) (σ : Equiv.Perm A) (d : ℕ) :
    |pauliRaw B σ 0 d| ≤ (B.card : ℝ)^d * weight 0 σ := by
  rw [pauli_zero,weight_color,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  by_cases h : u ∘ σ = u
  · rw [ite_eq_left h, ite_eq_left h, zero_mul,Real.exp_zero,mul_one,abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [spinValue_abs,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  simp [h]

private theorem pauli_insert_pair (B : Finset A) (σ : Equiv.Perm A) (j d : ℕ) (x y : A)
    (T : ℝ) (hT : 0 ≤ T)
    (ha : ∀ ρ, |pauliRaw B ρ j d| ≤ T * weight 0 ρ) :
    |trace (blockZ B ^ d * FSM.T σ * spinPair x y * spinK B ^ j)| ≤
      2 * T * weight 0 σ := by
  have ht := mul_nonneg hT (weight_pos 0 σ).le
  by_cases he : x = y
  · subst y
    rw [spinPair_self,Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,
      smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
    change (3:ℝ)/4 * |pauliRaw B σ j d| ≤ _
    linarith only [ha σ, ht]
  rw [spinPair_ne he,mul_add,Matrix.mul_smul,mul_one,Matrix.mul_smul,
    Matrix.mul_assoc (blockZ B ^ d), FSM.T_mul, add_mul,
    Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  change (1:ℝ)/4 * |pauliRaw B σ j d| +
    1/2 * |pauliRaw B (σ * Equiv.swap x y) j d| ≤ _
  linarith only [ha σ, ha (σ * Equiv.swap x y),
    mul_le_mul_of_nonneg_left (weight_swap_le 0 σ x y) hT, ht]

theorem pauli_bound (B : Finset A) (σ : Equiv.Perm A) (j d : ℕ) :
    |pauliRaw B σ j d| ≤ 2^j * (B.card : ℝ)^(2*j+d) * weight 0 σ := by
  induction j generalizing σ with
  | zero => simpa using pauli_zero_bound B σ d
  | succ j ih =>
    let T := (2:ℝ)^j * (B.card : ℝ)^(2*j+d)
    have he : spinK B ^ (j+1) = (∑ x ∈ B, ∑ y ∈ B, spinPair x y) * spinK B ^ j := by
      rw [← spinK_sum,pow_succ']
    rw [pauliRaw, he, ← Matrix.mul_assoc]
    simp only [mul_sum,sum_mul,trace_sum]
    calc
      _ ≤ ∑ _x ∈ B, ∑ _y ∈ B, 2 * T * weight 0 σ := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        exact pauli_insert_pair B σ j d x y T (by unfold T; positivity) ih
      _ = _ := by
        rw [show 2*(j+1)+d = 2*j+d+2 by omega,pow_add,pow_succ]
        simp only [sum_const,nsmul_eq_mul,T]
        ring

/-- Unnormalized moments with permutation-dependent coefficients. -/
def pauliSum (B : Finset A) (W : Equiv.Perm A → ℝ) (j d : ℕ) : ℝ :=
  ∑ σ, W σ * pauliRaw B σ j d

def pauliMean (B : Finset A) (W : Equiv.Perm A → ℝ) (j d : ℕ) : ℝ :=
  pauliSum B W j d / (B.card : ℝ)^(2*j+d)

theorem pauli_sum_bound (B : Finset A) (W : Equiv.Perm A → ℝ)
    (hw : ∑ σ, |W σ| * weight 0 σ ≤ 1) (j d : ℕ) :
    |pauliSum B W j d| ≤ 2^j * (B.card : ℝ)^(2*j+d) := by
  unfold pauliSum
  calc
    _ ≤ 2^j * (B.card : ℝ)^(2*j+d) * (∑ σ, |W σ| * weight 0 σ) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (pauli_bound B σ j d) (abs_nonneg (W σ))).trans_eq ?_
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hw

theorem pauli_sum_eq (B : Finset A) (W : Equiv.Perm A → ℝ) (j n : ℕ) :
    2 * pauliSum B W j (n+1) =
      ∑ i ∈ range n, (n.choose i : ℝ) *
        (pauliSum B W (j+1) i - pauliSum B W j (i+2) - pauliSum B W j (i+1)) := by
  unfold pauliSum
  rw [mul_sum]
  simp_rw [mul_left_comm (2:ℝ) (W _),pauli_raw_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun σ _ => by ring

end FTOD

end
