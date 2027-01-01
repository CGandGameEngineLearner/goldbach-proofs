import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourTrace

noncomputable section
namespace FTOD.Axis
open NormedSpace Matrix Filter
open scoped Topology

variable {l : ℕ} {β m t : ℝ} {B G : Finset (X l)}

def secant (l : ℕ) (β t x : ℝ) := (press β (t*x) l - press β 0 l) / t

def fixed (l : ℕ) (β t : ℝ) (D : SpinOp (X l)) (x : ℝ) :=
  Real.log (raw l β t D x / part l β 0) / (t*(V l:ℝ))

lemma fixed_lower (hb : 0 < β) (ht : 0 < t) {D : SpinOp (X l)}
    (hd : D.transpose = D) (x : ℝ) :
    secant l β t x - mean l β (t*x) D / (V l:ℝ) ≤ fixed l β t D x := by
  have he := Real.log_le_log (mul_pos (Real.exp_pos _) (part_pos l hb _))
    (raw_lower hb hd t x)
  rw [Real.log_mul (Real.exp_pos _).ne' (part_pos l hb _).ne',Real.log_exp] at he
  rw [fixed, Real.log_div (raw_pos hb hd _ _).ne' (part_zero l hb).ne',secant,press,press,
    le_div_iff₀ (mul_pos ht (volume_pos _))]
  have hu : (V l : ℝ) ≠ 0 := (volume_pos _).ne'
  have hh : ((Real.log (part l β (t*x)) / (V l : ℝ) - 3 * β / 2 -
      (Real.log (part l β 0) / (V l : ℝ) - 3 * β / 2)) / t -
      mean l β (t*x) D / (V l:ℝ)) * (t * (V l:ℝ)) =
      -t * mean l β (t*x) D + Real.log (part l β (t*x)) - Real.log (part l β 0) := by
    field_simp
    ring
  rw [hh]
  exact sub_le_sub he le_rfl

lemma fixed_upper (hb : 0 < β) (ht : 0 < t) {D : SpinOp (X l)}
    (hd : D.transpose = D) (hc : Commute D (spinM (X l)))
    (hq : (completed l m D).PosSemidef) (x : ℝ) :
    fixed l β t D x ≤ m^2 + secant l β t (x-2*m) := by
  have he := Real.log_le_log (raw_pos hb hd t x) (raw_upper hc hq ht.le β x)
  rw [Real.log_mul (Real.exp_pos _).ne' (part_pos l hb _).ne', Real.log_exp] at he
  rw [fixed, Real.log_div (raw_pos hb hd _ _).ne' (part_zero l hb).ne',secant,press,press,
    div_le_iff₀ (mul_pos ht (volume_pos _))]
  refine (sub_le_sub he le_rfl).trans_eq ?_
  have hu : (V l : ℝ) ≠ 0 := (volume_pos _).ne'
  field_simp
  ring

lemma Tiling.lower (h : Tiling B G) (hb : 0 < β) (ht : 0 < t) (x : ℝ) :
    secant l β t x - mean l β (t*x) (casimir B) ≤ fixed l β t (quad B G) x := by
  rw [← h.representative]
  exact fixed_lower hb ht (quad_transpose _ _) _

lemma Tiling.upper (h : Tiling B G) (hb : 0 < β) (ht : 0 < t) (m x : ℝ) :
    fixed l β t (quad B G) x ≤ m^2 + secant l β t (x-2*m) :=
  fixed_upper hb ht (quad_transpose B G) (quad_commute B G) (h.square m) x

lemma Tiling.zero (h : Tiling B G) (hb : 0 < β) (ht : 0 < t) :
    -thermal l β (casimir B) ≤ fixed l β t (quad B G) 0 := by
  have he := h.lower hb ht 0
  simp only [secant, mul_zero,sub_self, zero_div, zero_sub, mean, tilted_zero] at he
  exact he

variable {s : Scale} {P : ℝ → ℝ} {u : ℕ → ℝ}
variable {grids : ∀ n, Finset (X (s.l n))}

/-- A pointwise pressure comparison is needed at finitely many arguments
only. The error is divided by the varying field scale. -/
def Tracks (s : Scale) (β : ℝ) (P : ℝ → ℝ) (u : ℕ → ℝ) (x : ℝ) :=
  Tendsto (fun n => ((press β (u n*x) (s.l n) - press β 0 (s.l n)) -
    (P (u n*x) - P 0)) / u n) atTop (𝓝 0)

lemma slope_right (hs : Slope P m) (ht : ∀ n, 0 < u n)
    (h0 : Tendsto u atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (P (u n*x) - P 0) / u n) atTop (𝓝 (m*x)) := by
  have hq : Tendsto (fun n => (P (u n*x) - P 0) / (u n*x)) atTop (𝓝 m) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨d,hd,hh⟩ := hs ε hε
    have hw : Tendsto (fun n => u n*x) atTop (𝓝 0) := by
      simpa only [zero_mul] using h0.mul_const x
    filter_upwards [hw.eventually (gt_mem_nhds hd)] with n hn
    rw [Real.dist_eq]
    exact hh _ (mul_pos (ht n) hx) hn
  refine (hq.mul_const x).congr' (Eventually.of_forall fun n => ?_)
  have hn := ht n
  field_simp

lemma Tracks.limit {x : ℝ} (h : Tracks s β P u x) (hs : Slope P m)
    (ht : ∀ n, 0 < u n) (h0 : Tendsto u atTop (𝓝 0)) (hx : 0 < x) :
    Tendsto (fun n => secant (s.l n) β (u n) x) atTop (𝓝 (m*x)) := by
  have he := Tendsto.add h (slope_right hs ht h0 hx)
  rw [zero_add] at he
  exact he.congr' (Eventually.of_forall fun n => by rw [← add_div, sub_add_cancel]; rfl)

def tiledRate (s : Scale) (β : ℝ) (u : ℕ → ℝ)
    (grids : ∀ n, Finset (X (s.l n))) (n : ℕ) :=
  fixed (s.l n) β (u n) (quad (s.block n) (grids n))

def Aligned (s : Scale) (β m : ℝ) (u : ℕ → ℝ) (x : ℝ) :=
  Tendsto (fun n => mean (s.l n) β (u n*x) (casimir (s.block n))) atTop (𝓝 (m^2))

theorem tilted_limit (hb : 0 < β) (hm : m ≤ 1/2)
    (hG : ∀ n, Tiling (s.block n) (grids n)) (ht : ∀ n, 0 < u n)
    (h0 : Tendsto u atTop (𝓝 0)) (hs : Slope P m)
    {x : ℝ} (hx : 1 < x) (h₁ : Tracks s β P u x) (h₂ : Tracks s β P u (x-2*m))
    (ha : Aligned s β m u x) :
    Tendsto (fun n => tiledRate s β u grids n x) atTop (𝓝 (m*x-m^2)) := by
  have hlo := (h₁.limit hs ht h0 (by linarith)).sub ha
  have hhi := (h₂.limit hs ht h0 (by linarith)).const_add (m^2)
  rw [show m^2 + m*(x-2*m) = m*x-m^2 by ring] at hhi
  exact hlo.squeeze hhi (fun n => (hG n).lower hb (ht n) x)
    (fun n => (hG n).upper hb (ht n) m x)

def Probe (x : ℝ) := x = 2 ∨ x = 3 ∨ x = 4

structure Pressures (s : Scale) (β m : ℝ) (P : ℝ → ℝ) (u : ℕ → ℝ) : Prop where
  slope : Slope P m
  bound : m ≤ 1/2
  track : ∀ x, Probe x → Tracks s β P u x
  shifted : ∀ x, Probe x → Tracks s β P u (x-2*m)

theorem Pressures.fields (h : Pressures s β m P u) (hb : 0 < β)
    (hG : ∀ n, Tiling (s.block n) (grids n)) (ht : ∀ n, 0 < u n)
    (h0 : Tendsto u atTop (𝓝 0)) (ha : ∀ x, Probe x → Aligned s β m u x) :
    ThreeFields (tiledRate s β u grids) m := by
  have he (x : ℝ) (hx : Probe x) (hp : 1 < x) :=
    tilted_limit hb h.bound hG ht h0 h.slope hp (h.track x hx) (h.shifted x hx) (ha x hx)
  exact ⟨he 2 (Or.inl rfl) (by norm_num), he 3 (Or.inr (Or.inl rfl)) (by norm_num),
    he 4 (Or.inr (Or.inr rfl)) (by norm_num)⟩

lemma zero_lower (hG : ∀ n, Tiling (s.block n) (grids n)) (hb : 0 < β)
    (ht : ∀ n, 0 < u n) (n : ℕ) :
    -(3 * s.expect β n (fun w => meanSpin (s.block n) w ^ 2)) ≤ tiledRate s β u grids n 0 := by
  rw [← s.sphere_one]
  have hh := (hG n).zero hb (ht n)
  rw [Scale.sphere,pow_one]
  exact hh

theorem floor_of_replicas (hb : 0 < β) (hP : Pressures s β m P u)
    (hG : ∀ n, Tiling (s.block n) (grids n))
    (ha : ∀ x, Probe x → Aligned s β m u x)
    {a : ∀ n, Lee.Ensemble (X (s.l n))} {T ε Z₀ : ℕ → ℝ}
    (h : Lee.ReplicaInput s a u T ε Z₀ (tiledRate s β u grids)) :
    s.SquareFloor β m :=
  h.squareFloor (hP.fields hb hG h.small h.vanishes ha) β
    (Eventually.of_forall (zero_lower hG hb h.small))

end FTOD.Axis

end

noncomputable section
namespace FTOD.Axis
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {l : ℕ} {β h : ℝ}

def az (B : Finset (X l)) := (B.card:ℝ)⁻¹ • blockZ B
def ax (B : Finset (X l)) := (B.card:ℝ)⁻¹ • blockX B
def aj (B : Finset (X l)) := (B.card:ℝ)⁻¹ • blockJ B

lemma az_sym (B : Finset (X l)) : (az B).transpose = az B := by
  rw [az,transpose_smul,blockZ_transpose]

lemma ax_sym (B : Finset (X l)) : (ax B).transpose = ax B := by
  rw [ax,transpose_smul,blockX_transpose]

lemma tilt_sym (l : ℕ) (β h : ℝ) : (tilted l β h).transpose = tilted l β h := by
  rw [tilted, ← Matrix.exp_transpose,transpose_add,transpose_smul,heat_symmetric,Lee.spinM_symm]

lemma mean_add (β h : ℝ) (D E : SpinOp (X l)) :
    mean l β h (D+E) = mean l β h D + mean l β h E := by
  simp only [mean,add_mul,trace_add,add_div]

lemma mean_sub (β h : ℝ) (D E : SpinOp (X l)) :
    mean l β h (D-E) = mean l β h D - mean l β h E := by
  simp only [mean,sub_mul,trace_sub,sub_div]

lemma mean_neg (β h : ℝ) (D : SpinOp (X l)) :
    mean l β h (-D) = -mean l β h D := by simp only [mean,neg_mul,trace_neg,neg_div]

lemma mean_smul (β h t : ℝ) (D : SpinOp (X l)) :
    mean l β h (t • D) = t * mean l β h D := by
  rw [mean,mean,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc]

lemma mean_one (l : ℕ) (hb : 0 < β) (h : ℝ) :
    mean l β h 1 = 1 := by rw [mean,one_mul,tilted_trace,div_self (part_pos _ hb _).ne']

lemma mean_T (β h : ℝ) (D : SpinOp (X l)) :
    mean l β h D.transpose = mean l β h D := by
  rw [mean,mean,← trace_transpose (D.transpose * _),transpose_mul,transpose_transpose,
    tilt_sym,trace_mul_comm]

lemma mean_psd (hb : 0 < β) {D : SpinOp (X l)} (hp : D.PosSemidef) (h : ℝ) :
    0 ≤ mean l β h D :=
  div_nonneg (FSM.trace_psd_mul hp (tilted_pos _ _ _)) (part_pos l hb _).le

lemma mean_sq (hb : 0 < β) {D : SpinOp (X l)} (hs : D.transpose = D) (h : ℝ) :
    0 ≤ mean l β h (D^2) := by
  have he := FSM.psd_tm D
  rw [hs] at he
  rw [sq]
  exact mean_psd hb he h

lemma mean_abs (hb : 0 < β) (D : SpinOp (X l)) (h : ℝ) :
    |mean l β h D| ≤ ‖D‖ := by
  let A := spinH l β + h • spinM (X l)
  let U := exp ((1/2:ℝ) • A)
  have hs : U.transpose * U = tilted l β h := by
    have ha : A.transpose = A := by
      unfold A
      rw [transpose_add,transpose_smul,heat_symmetric,Lee.spinM_symm]
    unfold U
    rw [← Matrix.exp_transpose, transpose_smul, ha, half_exp,one_smul]
    rfl
  have hu : U.transpose = U := by
    unfold U A
    rw [← Matrix.exp_transpose,transpose_smul,transpose_add,transpose_smul,
      heat_symmetric,Lee.spinM_symm]
  have he := Pack.ev_le U D
  rw [Pack.ev,Pack.energy,hs,tilted_trace,trace_mul_cycle,← hu,transpose_transpose,hs,trace_mul_comm] at he
  rw [mean,abs_div,abs_of_pos (part_pos _ hb _),div_le_iff₀ (part_pos _ hb _)]
  exact he

lemma mean_CS (hb : 0 < β) {D E : SpinOp (X l)}
    (hd : D.transpose = D) (he : E.transpose = E) (h : ℝ) {r : ℝ} (hr : 0 < r) :
    -(r * mean l β h (D^2) + mean l β h (E^2) / r) ≤ 2 * mean l β h (D*E) := by
  have hu := FSM.psd_tm (r • D + E)
  rw [transpose_add,transpose_smul,hd,he,add_mul,mul_add,mul_add,
    Matrix.smul_mul,Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hu
  have hw := mean_psd hb hu h
  rw [mean_add,mean_add,mean_add,mean_smul,mean_smul,mean_smul,
    ← mean_T β h (E*D),transpose_mul,hd,he] at hw
  rw [sq,sq]
  field_simp
  linarith

private lemma norm_slot {D : SpinOp (X l)}
    (he : D.transpose * D = (1/4:ℝ) • (1 : SpinOp (X l))) : ‖D‖ ≤ 1/2 := by
  have hp := Matrix.l2_opNorm_conjTranspose_mul_self D
  rw [conjTranspose_eq_transpose_of_trivial,he,norm_smul,norm_one] at hp
  norm_num [Real.norm_eq_abs] at hp
  nlinarith

lemma spinX_norm (i : X l) : ‖spinX i‖ ≤ 1/2 := by
  apply norm_slot
  rw [spinX_transpose]
  ext a b
  rw [spinX_mul,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp [spinX,spinFlip_twice,eq_comm]
  split <;> norm_num

lemma spinJ_norm (i : X l) : ‖spinJ i‖ ≤ 1/2 := by
  apply norm_slot
  rw [spinJ_transpose,neg_mul]
  ext a b
  rw [Matrix.neg_apply,spinJ_mul,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [spinJ,spinFlip_twice,spinFlip_self,spinValue_not]
  by_cases h : a = b
  · simp [h,spinValue_sq]
  simp [h,Ne.symm h]

private lemma norm_site (D : X l → SpinOp (X l)) (hd : ∀ i, ‖D i‖ ≤ 1/2)
    (B : Finset (X l)) : ‖(B.card:ℝ)⁻¹ • ∑ i ∈ B, D i‖ ≤ 1/2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he := (norm_sum_le B D).trans (sum_le_sum fun i _ => hd i)
  rw [sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rcases (Nat.cast_nonneg (α:=ℝ) B.card).eq_or_lt with hn|hn
  · rw [← hn]
    norm_num
  rw [inv_mul_cancel_left₀ hn.ne']

lemma ax_norm (B : Finset (X l)) : ‖ax B‖ ≤ 1/2 := norm_site spinX spinX_norm B
lemma aj_norm (B : Finset (X l)) : ‖aj B‖ ≤ 1/2 := norm_site spinJ spinJ_norm B

private lemma slotXZ (i j : X l) :
    spinZ j * spinX i - spinX i * spinZ j = if i = j then spinJ i else 0 := by
  ext a b
  rw [Matrix.sub_apply,spinZ_mul,spinX_mul,spinZ,diagonal_apply]
  by_cases hi : i = j
  · subst j
    by_cases ha : b = spinFlip i a
    · subst b
      simp [spinX,spinJ,spinFlip_self,spinValue_not]
      ring
    simp [spinX,spinJ,ha,Ne.symm ha]
  rw [spinFlip_other (Ne.symm hi)]
  by_cases ha : b = spinFlip i a <;> simp [spinX,hi,ha,eq_comm]
  ring

private lemma slotJZ (i j : X l) :
    spinZ j * spinJ i - spinJ i * spinZ j = if i = j then spinX i else 0 := by
  ext a b
  rw [Matrix.sub_apply,spinZ_mul,spinJ_mul,spinZ,diagonal_apply]
  by_cases hi : i = j
  · subst j
    by_cases ha : b = spinFlip i a
    · subst b
      simp [spinX,spinJ,spinFlip_self,spinValue_not,spinValue_sq]
      norm_num
    simp [spinX,spinJ,ha,Ne.symm ha]
  rw [spinFlip_other (Ne.symm hi)]
  by_cases ha : b = spinFlip i a <;> simp [spinJ,hi,ha,eq_comm,mul_comm]

private lemma sumZ_comm (D E : X l → SpinOp (X l))
    (he : ∀ i j, spinZ j * D i - D i * spinZ j = if i = j then E i else 0)
    (B C : Finset (X l)) (h : B ⊆ C) :
    blockZ C * (∑ i ∈ B, D i) - (∑ i ∈ B, D i) * blockZ C = ∑ i ∈ B, E i := by
  rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [blockZ,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  simp only [he,sum_ite_eq,ite_eq_left (h hi)]

lemma az_ax (B : Finset (X l)) :
    az B * ax B - ax B * az B = (B.card:ℝ)⁻¹ • aj B := by
  rw [az,ax,aj,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    ← smul_sub, ← smul_sub]
  exact congrArg ((B.card:ℝ)⁻¹ • ·) (congrArg ((B.card:ℝ)⁻¹ • ·)
    (sumZ_comm _ _ slotXZ B B (Finset.Subset.refl _)))

lemma casimir_mean (B : Finset (X l)) (β h : ℝ) :
    mean l β h (casimir B) = mean l β h (az B ^ 2) + 2 * mean l β h (ax B ^ 2) := by
  have hc : Commute (tilted l β h) (spinM (X l)) :=
    ((spinH_commute l β).add_left ((Commute.refl _).smul_left h)).exp_left
  have hz := trace_spin_derivation hc (blockX B) (blockJ B)
  have hx := sumZ_comm _ _ slotXZ B univ (subset_univ _)
  have hj := sumZ_comm _ _ slotJZ B univ (subset_univ _)
  rw [blockZ_univ] at hx hj
  change spinM (X l)*blockX B - blockX B*spinM (X l) = blockJ B at hx
  change spinM (X l)*blockJ B - blockJ B*spinM (X l) = blockX B at hj
  rw [hx,hj] at hz
  simp only [casimir,spinK,az,ax,mean_smul,mean_add,mean_sub,smul_pow,inv_pow]
  have he : mean l β h (blockJ B ^ 2) = -mean l β h (blockX B ^ 2) := by
    rw [mean,mean,sq,sq,eq_neg_of_add_eq_zero_left hz, neg_div]
  rw [he]
  ring

end FTOD.Axis

end
