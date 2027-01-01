import Conjectures.EdgePublic.FerroTrueOrbitDensity.EvenThermal

noncomputable section
namespace FTOD.Scale

open Filter Finset Matrix
open scoped Classical Topology

variable (s : Scale) {β m : ℝ}

private theorem coord_major (hb : 0 < β) (hm : 0 ≤ m) (q n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    s.coord β q n ≤ (m+δ)^(2*q) + s.expect β n (fun w =>
      if m+δ < |meanSpin (s.block n) w| then 1 else 0) := by
  have hpoint (w : Sample (s.l n)) :
      meanSpin (s.block n) w ^ (2*q) ≤ (m+δ)^(2*q) +
        (if m+δ < |meanSpin (s.block n) w| then 1 else 0) := by
    have hnn := (even_two_mul q).pow_nonneg (meanSpin (s.block n) w)
    rw [← abs_of_nonneg hnn,abs_pow]
    split
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      exact pow_le_one₀ (abs_nonneg _) ((meanSpin_bound _ _).trans (by norm_num))
    · rename_i h
      rw [add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h) _
  unfold coord expect
  refine (sum_le_sum (s:=univ) (fun w _ =>
    mul_le_mul_of_nonneg_left (hpoint w) (law_nn hb w))).trans_eq ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, law_sum _ hb, one_mul]

/-- The crude polynomial loss on the upper moment bound is enough. -/
theorem sphere_crude (hb : 0 < β) (hm : 0 ≤ m) (ht : s.Tail β m)
    (q : ℕ) (b : ℝ) (h : (2*(q:ℝ)+1) * m^(2*q) < b) :
    ∀ᶠ n : ℕ in atTop, s.sphere β q n < b := by
  let c := 2*(q:ℝ)+1
  have lim : Tendsto (fun δ : ℝ => c * (m+δ)^(2*q)) (𝓝[>] 0) (𝓝 (c*m^(2*q))) := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using (((hid.const_add m).pow (2*q)).const_mul c)
  obtain ⟨δ,hd,hδ⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (lim.eventually_lt_const h)).exists
  have hl := (s.rotate_unmarked hb q).add (((ht δ hd).const_add ((m+δ)^(2*q))).const_mul c)
  rw [zero_add,add_zero] at hl
  filter_upwards [hl.eventually_lt_const hδ] with n hn
  have hs := mul_le_mul_of_nonneg_left (s.coord_major hb hm q n hd)
    (by unfold c; positivity : 0 ≤ c)
  unfold c at hn hs
  linarith only [hn,hs]

private theorem dyadic_choice (q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ j : ℕ, (2*((q*2^j : ℕ):ℝ)+1) * a^(2^j) < b^(2^j) := by
  have hbp := ha.trans_lt hb
  have hr := div_nonneg ha hbp.le
  have hlt : a/b < 1 := (div_lt_one hbp).mpr hb
  have ht : Tendsto (fun n : ℕ => (2*(q:ℝ)*n+1) * (a/b)^n) atTop (𝓝 0) := by
    have hl := ((tendsto_self_mul_const_pow_of_lt_one hr hlt).const_mul (2*(q:ℝ))).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt)
    rw [mul_zero,zero_add] at hl
    exact hl.congr fun n => by ring
  have hs := ht.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  obtain ⟨j,hj⟩ := (hs.eventually_lt_const zero_lt_one).exists
  simp only [Function.comp_apply, div_pow, ← mul_div_assoc] at hj
  rw [div_lt_one (pow_pos hbp _)] at hj
  refine ⟨j, ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  exact hj

theorem sphere_upper (hb : 0 < β) (hm : 0 ≤ m) (ht : s.Tail β m)
    (q : ℕ) (b : ℝ) (h : m^(2*q) < b) :
    ∀ᶠ n : ℕ in atTop, s.sphere β q n < b := by
  obtain ⟨j,hj⟩ := dyadic_choice q (pow_nonneg hm (2*q)) h
  rw [← pow_mul, Nat.mul_assoc 2 q] at hj
  filter_upwards [s.sphere_crude hb hm ht (q*2^j) (b^(2^j)) hj] with n hn
  by_contra! he
  exact (not_le.mpr hn) ((pow_le_pow_left₀ ((pow_nonneg hm _).trans h.le) he _).trans
    (s.sphere_dyadic hb q j n))

theorem sphere_lower (hb : 0 < β) (hs : s.SquareFloor β m)
    (q : ℕ) (b : ℝ) (h : b < m^(2*q)) :
    ∀ᶠ n : ℕ in atTop, b < s.sphere β q n := by
  cases q with
  | zero =>
    simp only [Nat.mul_zero,pow_zero] at h
    exact Eventually.of_forall fun n => h.trans_eq (s.sphere_zero hb n).symm
  | succ q =>
    rw [pow_mul] at h
    let a := m^2
    let C := ((q:ℝ)+1) * a^q
    have hl : Tendsto (fun δ : ℝ => a^(q+1) + C * (a - δ - a))
        (𝓝[>] 0) (𝓝 (a^(q+1))) := by
      have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (((((tendsto_const_nhds (x:=a)).sub hid).sub_const a).const_mul C).const_add
        (a^(q+1)))
    obtain ⟨δ,hd,hδ⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (hl.eventually_const_lt h)).exists
    filter_upwards [hs δ hd] with n hn
    rw [← s.sphere_one β n] at hn
    have hc : 0 ≤ C := by unfold C a; positivity
    have hstep := add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hn a) hc)
      (a^(q+1))
    exact hδ.trans_le (hstep.trans (s.sphere_tangent hb q n (sq_nonneg m)))

theorem sphere_tendsto (hb : 0 < β) (hm : 0 ≤ m)
    (hs : s.SquareFloor β m) (ht : s.Tail β m) (q : ℕ) :
    Tendsto (s.sphere β q) atTop (𝓝 (m^(2*q))) :=
  tendsto_order.mpr ⟨s.sphere_lower hb hs q, s.sphere_upper hb hm ht q⟩

theorem centered_square_zero (hb : 0 < β) (hm : 0 ≤ m)
    (hs : s.SquareFloor β m) (ht : s.Tail β m) (q : ℕ) :
    Tendsto (fun n => thermal (s.l n) β (s.centered m q n ^ 2)) atTop (𝓝 0) := by
  have he := ((s.sphere_tendsto hb hm hs ht (2*q)).sub
    ((s.sphere_tendsto hb hm hs ht q).const_mul (2*m^(2*q)))).add_const ((m^(2*q))^2)
  have hzero : m^(2*(2*q)) - 2*m^(2*q)*m^(2*q) + (m^(2*q))^2 = 0 := by
    rw [pow_mul m 2 (2*q), pow_right_comm]
    ring
  rw [hzero] at he
  simp only [s.centered_square hb]
  exact he

theorem even_of_floor (hb : 0 < β) (hm : 0 ≤ m)
    (hs : s.SquareFloor β m) (ht : s.Tail β m) (q : ℕ) :
    s.EvenLimit β m q := by
  have he := ((s.sphere_tendsto hb hm hs ht (q+1)).sub (s.rotate_unmarked hb (q+1))).div_const
    (2*((q+1:ℕ):ℝ)+1)
  rw [sub_zero,show 2*(q+1) = 2*q+2 by omega,show 2*((q+1:ℕ):ℝ)+1 = 2*(q:ℝ)+3
    by push_cast; ring] at he
  unfold EvenLimit
  refine he.congr fun n => ?_
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ (by positivity)]
  unfold coord
  rw [show 2*(q+1) = 2*q+2 by omega]

end FTOD.Scale

end

noncomputable section
namespace FTOD
open Matrix Finset NormedSpace
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def RowCost (M : FSM.Mat ι) (c : ℝ) : Prop := ∀ i, ∑ j, |M i j| ≤ c

namespace RowCost
variable {P Q : FSM.Mat ι} {a b : ℝ}

theorem one : RowCost (1 : FSM.Mat ι) 1 := by
  intro i
  simp [Matrix.one_apply,abs_ite]

omit [DecidableEq ι] in
theorem sub (hP : RowCost P a) (hQ : RowCost Q b) : RowCost (P-Q) (a+b) := by
  intro i
  simp only [Matrix.sub_apply]
  refine le_trans (sum_le_sum fun j _ => abs_sub _ _) ?_
  rw [sum_add_distrib]
  exact add_le_add (hP i) (hQ i)

omit [DecidableEq ι] in
theorem add (hP : RowCost P a) (hQ : RowCost Q b) : RowCost (P+Q) (a+b) := by
  intro i
  simp only [Matrix.add_apply]
  refine le_trans (sum_le_sum fun j _ => abs_add_le _ _) ?_
  rw [sum_add_distrib]
  exact add_le_add (hP i) (hQ i)

omit [DecidableEq ι] in
theorem smul (hP : RowCost P a) (b : ℝ) : RowCost (b • P) (|b| * a) := by
  intro i
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hP i) (abs_nonneg _)

omit [DecidableEq ι] in
theorem weaken (hP : RowCost P a) (h : a ≤ b) : RowCost P b :=
  fun i => (hP i).trans h

omit [DecidableEq ι] in
theorem sum {I : Type} (s : Finset I) (M : I → FSM.Mat ι) {c : ℝ}
    (h : ∀ i, RowCost (M i) c) : RowCost (∑ i ∈ s, M i) (s.card * c) := by
  intro x
  simp only [Matrix.sum_apply]
  refine le_trans (sum_le_sum fun y _ => abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => h i x)).trans_eq (by rw [sum_const,nsmul_eq_mul])

omit [DecidableEq ι] in
theorem mul (hP : RowCost P a) (hQ : RowCost Q b) (hb : 0 ≤ b) :
    RowCost (P*Q) (a*b) := by
  intro i
  simp only [Matrix.mul_apply]
  refine le_trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _) ?_
  simp only [abs_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hP i) hb)
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hQ k) (abs_nonneg _)

theorem pow (hP : RowCost P a) (ha : 0 ≤ a) (n : ℕ) : RowCost (P^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (ι:=ι))
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hP ha

theorem bound (hP : RowCost P a) (hs : Pᵀ = P) :
    (a • (1 : FSM.Mat ι) - P).PosSemidef := by
  refine FSM.psd_of (by rw [transpose_sub,transpose_smul,transpose_one,hs]) ?_
  intro v
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg]
  have symm (i j : ι) : P j i = P i j := congrFun (congrFun hs i) j
  have ht : (∑ i, ∑ j, |P i j| * v i ^ 2) ≤ a * (v ⬝ᵥ v) := by
    rw [dotProduct,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul,← sq]
    exact mul_le_mul_of_nonneg_right (hP i) (sq_nonneg _)
  have ht' : (∑ i, ∑ j, |P i j| * v j ^ 2) ≤ a * (v ⬝ᵥ v) := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) ht
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm i j]
  have hz : 2 * (v ⬝ᵥ P *ᵥ v) ≤
      (∑ i, ∑ j, |P i j| * v i ^ 2) + (∑ i, ∑ j, |P i j| * v j ^ 2) := by
    simp only [Matrix.mulVec,dotProduct,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    calc
      _ ≤ |2 * (v i * (P i j * v j))| := le_abs_self _
      _ ≤ _ := by
        simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hd := mul_nonneg (abs_nonneg (P i j)) (sq_nonneg (|v i|-|v j|))
        rw [sub_sq,sq_abs,sq_abs] at hd
        linarith only [hd]
  linarith only [ht,ht',hz]

end RowCost

variable {l : ℕ}

theorem pauli_word_cost (σ : Equiv.Perm (X l)) : RowCost (FSM.T σ) 1 := by
  intro i
  simp [FSM.T,abs_ite]

theorem pauli_pair_cost (x y : X l) : RowCost (spinPair x y) 1 := by
  by_cases h : x = y
  · subst y
    rw [spinPair_self]
    exact (RowCost.one.smul _).weaken (by norm_num)
  rw [spinPair_ne h]
  exact ((RowCost.one.smul _).add ((pauli_word_cost _).smul _)).weaken (by norm_num)

theorem casimir_cost (B : Finset (X l)) : RowCost (casimir B) 1 := by
  unfold casimir
  rw [spinK_sum]
  have h := RowCost.sum B (fun i => ∑ j ∈ B, spinPair i j)
    (fun i => RowCost.sum B (fun j => spinPair i j) (pauli_pair_cost i))
  refine (h.smul _).weaken ?_
  rw [abs_of_nonneg (by positivity),mul_one,← sq]
  exact inv_mul_le_one

namespace Scale

theorem centered_symm (s : Scale) (m : ℝ) (q n : ℕ) :
    (s.centered m q n)ᵀ = s.centered m q n := by
  simp only [centered,transpose_sub,transpose_pow,casimir_transpose,transpose_smul,transpose_one]

theorem centered_bound (s : Scale) (m : ℝ) (q n : ℕ) :
    ((1 + |m^(2*q)|)^2 • (1 : SpinOp (X (s.l n))) -
      (s.centered m q n)^2).PosSemidef := by
  have h : RowCost (s.centered m q n) (1 + |m^(2*q)|) := by
    simpa only [centered,one_pow,mul_one] using
      (((casimir_cost (s.block n)).pow zero_le_one q).sub (RowCost.one.smul (m^(2*q))))
  exact (h.pow (by positivity) 2).bound (by rw [transpose_pow,centered_symm])

end Scale
end FTOD

end
